/* 통신 형식, 특징 계산, 랜덤 포레스트, AI 판단. 화면과 무관한 계산만 모았다. (Python 버전과 같은 기준) */
(function (root) {
  "use strict";
  const CFG = {
    windowSeconds: 60, minSamples: 10, maxGap: 10, labelSeconds: 60,
    minRows: 60, minSegments: 3, maxRowsPerSegment: 60, minAccuracy: 0.7,
    minConfidence: 0.6, stableCount: 3, rangeMargin: 20, minCalibrationGap: 50,
    trees: 150, depth: 8, minLeaf: 5, bins: 255,
  };
  const PINS = [9, 10, 11];
  const TARGETS = {
    soil: { name: "토양 상태", labels: ["DRY", "OK", "WET"], range: "soil_mean", main: "soil",
      features: ["soil", "soil_mean", "soil_std", "soil_slope", "light_mean"] },
    lamp: { name: "4번 핀", labels: ["OFF", "ON"], range: "light_mean", main: "light",
      features: ["light", "light_mean", "light_std", "light_slope"] },
  };
  const KO = { DRY: "건조", OK: "적정", WET: "과습", OFF: "LOW", ON: "HIGH" };
  const COLUMNS = ["time", "timestamp", "session", "source", "soil", "light", "mode", "soil_pin", "lamp",
    "rule_pin", "rule_lamp", "model_id", "ai_soil", "ai_soil_conf", "ai_lamp", "ai_lamp_conf",
    "final_pin", "final_lamp", "label_soil", "label_lamp"];

  // ------------------------------------------------------------ 통신: $내용*체크섬
  function checksum(body) {
    let sum = 0;
    for (const c of body) sum ^= c.charCodeAt(0);
    return sum;
  }
  const encode = (body) => `$${body}*${checksum(body).toString(16).toUpperCase().padStart(2, "0")}\n`;
  function encodeMode(n, mode) {
    if (!["R", "A", "S"].includes(mode)) throw new Error("허용되지 않는 모드");
    return encode(`M,${n % 100000},${mode}`);
  }
  function encodeOutput(n, pin, lamp) {
    if (!PINS.includes(pin) || ![0, 1].includes(lamp)) throw new Error("허용되지 않는 출력");
    return encode(`O,${n % 100000},${pin},${lamp}`);
  }
  /** 검사를 통과하면 항목 목록, 아니면 null */
  function decode(line) {
    const match = /^\$([\x20-\x7e]+)\*([0-9A-Fa-f]{2})$/.exec(line.trim());
    return match && parseInt(match[2], 16) === checksum(match[1]) ? match[1].split(",") : null;
  }
  function parseFrame(p) {
    if (!p || p.length !== 10 || p[0] !== "D") return null;
    if (![1, 2, 3, 4, 6, 7, 8, 9].every((i) => /^\d+$/.test(p[i]))) return null;
    const f = { number: +p[1], millis: +p[2], soil: +p[3], light: +p[4], mode: p[5],
      soilPin: +p[6], lamp: +p[7], rulePin: +p[8], ruleLamp: +p[9] };
    const ok = f.soil <= 1023 && f.light <= 1023 && ["R", "A", "S"].includes(f.mode)
      && [0, ...PINS].includes(f.soilPin) && f.lamp <= 1 && PINS.includes(f.rulePin) && f.ruleLamp <= 1;
    return ok ? f : null;
  }

  // ------------------------------------------------------------ 특징: 최근 1분의 흐름
  function meanStd(v) {
    const mean = v.reduce((a, b) => a + b, 0) / v.length;
    return [mean, Math.sqrt(v.reduce((a, b) => a + (b - mean) ** 2, 0) / v.length)];
  }
  function slope(t, v) {
    const mt = meanStd(t)[0], mv = meanStd(v)[0];
    let top = 0, bottom = 0;
    for (let i = 0; i < t.length; i++) { top += (t[i] - mt) * (v[i] - mv); bottom += (t[i] - mt) ** 2; }
    return bottom ? (top / bottom) * 60 : 0;
  }
  class FeatureBuilder {
    constructor() { this.rows = []; }
    add(time, soil, light, compute = true) {
      const last = this.rows[this.rows.length - 1];
      if (last && !(time - last[0] >= 0 && time - last[0] <= CFG.maxGap)) this.rows = [];
      this.rows.push([time, soil, light]);
      while (time - this.rows[0][0] > CFG.windowSeconds) this.rows.shift();
      if (!compute || this.rows.length < CFG.minSamples) return null;
      const t = this.rows.map((r) => r[0] - time), s = this.rows.map((r) => r[1]), l = this.rows.map((r) => r[2]);
      const [sm, ss] = meanStd(s), [lm, ls] = meanStd(l), clock = new Date(time * 1000);
      const angle = 2 * Math.PI * (clock.getHours() + clock.getMinutes() / 60) / 24;
      return { soil, soil_mean: sm, soil_std: ss, soil_slope: slope(t, s), light, light_mean: lm, light_std: ls,
        light_slope: slope(t, l), hour_sin: Math.sin(angle), hour_cos: Math.cos(angle), hour: clock.getHours() };
    }
  }

  // ------------------------------------------------------------ 랜덤 포레스트
  function random(seed) {   // 같은 데이터면 같은 모델이 나오도록 고정된 난수를 쓴다
    return () => {
      seed = (seed + 0x6d2b79f5) | 0;
      let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }
  /** 특징마다 값을 구간으로 나눠 두면 갈림 기준을 빠르게 찾을 수 있다. */
  function makeBins(x) {
    const edges = [], codes = [];
    for (let f = 0; f < x[0].length; f++) {
      const sorted = x.map((r) => r[f]).sort((a, b) => a - b), cut = new Set();
      // 구간마다 값 사이의 빈틈이 가장 큰 곳을 고른다. 빈틈 가운데로 나눠야 새 데이터에도 잘 맞는다
      const unique = [...new Set(sorted)], size = Math.max(1, (unique.length - 1) / CFG.bins);
      for (let b = 0; b * size < unique.length - 1; b++) {
        let best = -1, gap = 0;
        for (let i = Math.floor(b * size) + 1; i <= Math.min(unique.length - 1, Math.floor((b + 1) * size)); i++) {
          if (unique[i] - unique[i - 1] > gap) { gap = unique[i] - unique[i - 1]; best = i; }
        }
        if (best > 0) cut.add((unique[best] + unique[best - 1]) / 2);
      }
      const e = [...cut].sort((a, b) => a - b).slice(0, CFG.bins);
      edges.push(e);
      codes.push(Uint8Array.from(x, (r) => { let k = 0; while (k < e.length && r[f] > e[k]) k++; return k; }));
    }
    return { edges, codes };
  }
  function growTree(data, y, weight, classes, index, depth, tryCount, rnd, gain) {
    const total = new Float64Array(classes);
    let sum = 0;
    for (const i of index) { total[y[i]] += weight[y[i]]; sum += weight[y[i]]; }
    const leaf = () => Array.from(total, (v) => +(v / sum).toFixed(4));
    let impurity = sum;
    for (const v of total) impurity -= (v * v) / sum;
    if (depth === 0 || index.length < 2 * CFG.minLeaf || impurity < 1e-9) return leaf();
    const order = data.edges.map((_, i) => i);
    for (let i = order.length - 1; i > 0; i--) { const j = Math.floor(rnd() * (i + 1)); [order[i], order[j]] = [order[j], order[i]]; }
    let best = null;
    let tried = 0;
    for (let k = 0; k < order.length && (tried < tryCount || !best); k++) {
      const f = order[k], bins = data.edges[f].length + 1;
      if (bins < 2) continue;
      const hist = new Float64Array(bins * classes), count = new Int32Array(bins), code = data.codes[f];
      for (const i of index) { hist[code[i] * classes + y[i]] += weight[y[i]]; count[code[i]]++; }
      if (count.some((v) => v === index.length)) continue;   // 여기서 값이 하나뿐인 특징은 후보로 세지 않는다
      tried++;
      const left = new Float64Array(classes);
      let n = 0;
      for (let b = 0; b < bins - 1; b++) {
        n += count[b];
        let ls = 0, lq = 0, rq = 0;
        for (let c = 0; c < classes; c++) {
          left[c] += hist[b * classes + c]; ls += left[c]; lq += left[c] ** 2; rq += (total[c] - left[c]) ** 2;
        }
        if (n < CFG.minLeaf || index.length - n < CFG.minLeaf) continue;
        const drop = impurity - (ls - lq / ls) - (sum - ls - rq / (sum - ls));
        if (drop > 1e-9 && (!best || drop > best.drop)) best = { f, b, drop };
      }
    }
    if (!best) return leaf();
    gain[best.f] += best.drop;
    const a = [], c = [], code = data.codes[best.f];
    for (const i of index) (code[i] <= best.b ? a : c).push(i);
    const next = (part) => growTree(data, y, weight, classes, part, depth - 1, tryCount, rnd, gain);
    return { f: best.f, t: data.edges[best.f][best.b], l: next(a), r: next(c) };
  }
  function balanced(y, classes) {
    const count = new Array(classes).fill(0);
    y.forEach((v) => count[v]++);
    return count.map((c) => (c ? y.length / (classes * c) : 0));
  }
  const pause = () => new Promise((resolve) => setTimeout(resolve, 0));
  async function trainForest(x, y, classes, tick = () => {}) {
    const data = makeBins(x), weight = balanced(y, classes), rnd = random(42), trees = [];
    const gain = new Array(x[0].length).fill(0), tryCount = Math.max(1, Math.floor(Math.sqrt(x[0].length)));
    let clock = Date.now();
    for (let t = 0; t < CFG.trees; t++) {
      const sample = Array.from({ length: x.length }, () => Math.floor(rnd() * x.length));
      trees.push(growTree(data, y, weight, classes, sample, CFG.depth, tryCount, rnd, gain));
      tick();
      if (Date.now() - clock > 40) { await pause(); clock = Date.now(); }   // 화면이 멈추지 않게 쉬어 간다
    }
    const all = gain.reduce((a, b) => a + b, 0) || 1;
    return { trees, importance: gain.map((g) => g / all) };
  }
  function trainThreshold(x, y, classes) {   // 비교용: 센서 하나로 배운 임계값
    const data = makeBins(x), zero = [0];
    return { trees: [growTree(data, y, balanced(y, classes), classes, x.map((_, i) => i), 2, 1, random(1), zero)] };
  }
  function predict(model, row) {
    let out = null;
    for (let node of model.trees) {
      while (!Array.isArray(node)) node = row[node.f] <= node.t ? node.l : node.r;
      out = out ? out.map((v, i) => v + node[i]) : node.slice();
    }
    return out.map((v) => v / model.trees.length);
  }
  const argmax = (v) => v.indexOf(Math.max(...v));

  // ------------------------------------------------------------ 라벨 데이터
  /** 라벨이 있는 줄의 특징을 계산하고, 이어서 기록한 구간마다 묶는다. */
  function labeledSegments(rows, target) {
    const column = `label_${target}`, sessions = new Map(), segments = [];
    for (const r of rows) { if (!sessions.has(r.session)) sessions.set(r.session, []); sessions.get(r.session).push(r); }
    for (const list of sessions.values()) {
      list.sort((a, b) => a.time - b.time);
      const builder = new FeatureBuilder();
      let current = null;
      for (const row of list) {
        const label = TARGETS[target].labels.includes(row[column]) ? row[column] : "";
        const features = builder.add(row.time, row.soil, row.light, !!label);
        if (!features) continue;
        const last = current && current.rows[current.rows.length - 1].row;
        if (!current || current.label !== label || row.time - last.time > 120) {
          current = { label, rows: [] };
          segments.push(current);
        }
        current.rows.push({ row, features });
      }
    }
    for (const s of segments) {   // 긴 한 구간이 학습을 독차지하지 않게 한다
      const n = s.rows.length, m = CFG.maxRowsPerSegment;
      if (n > m) s.rows = Array.from({ length: m }, (_, i) => s.rows[Math.round((i * (n - 1)) / (m - 1))]);
    }
    return segments;
  }
  function readiness(segments, target) {
    const counts = TARGETS[target].labels.map((label) => {
      const mine = segments.filter((s) => s.label === label);
      return { label, segments: mine.length, rows: mine.reduce((n, s) => n + s.rows.length, 0) };
    });
    return { counts, ready: counts.every((c) => c.rows >= CFG.minRows && c.segments >= CFG.minSegments) };
  }

  // ------------------------------------------------------------ 평가와 학습
  function scores(truth, guess, classes) {
    const table = Array.from({ length: classes }, () => new Array(classes).fill(0));
    truth.forEach((t, i) => table[t][guess[i]]++);
    const seen = table.map((r, i) => i).filter((i) => table[i].some((v) => v));
    const recall = seen.map((i) => table[i][i] / table[i].reduce((a, b) => a + b, 0));
    return { accuracy: seen.reduce((n, i) => n + table[i][i], 0) / truth.length,
      balanced: recall.reduce((a, b) => a + b, 0) / recall.length, table };
  }
  const calibrated = (s) => s.dry != null && s.wet != null && Math.abs(s.dry - s.wet) >= CFG.minCalibrationGap;
  /** 원본 규칙의 핀이 뜻하는 흙 상태. 보정 전에는 알 수 없다. */
  function pinToLabel(s) {
    if (!calibrated(s)) return null;
    return s.dry > s.wet ? { 9: "DRY", 10: "OK", 11: "WET" } : { 9: "WET", 10: "OK", 11: "DRY" };
  }
  function ruleGuess(row, target, settings) {
    if (target === "lamp") return row.rule_lamp;
    const map = pinToLabel(settings);
    return map ? TARGETS.soil.labels.indexOf(map[row.rule_pin]) : -1;
  }
  async function trainTarget(segments, target, settings, tick) {
    const info = TARGETS[target], classes = info.labels.length;
    const items = segments.flatMap((s, g) => s.rows.map((r) => ({ ...r, g, y: info.labels.indexOf(s.label) })));
    const hours = [...new Set(items.map((i) => i.features.hour))];
    const sessions = new Set(items.map((i) => i.row.session)).size;
    const usesTime = target === "lamp" && hours.length >= 8 && sessions >= 6;
    const features = usesTime ? [...info.features, "hour_sin", "hour_cos"] : info.features;
    const x = items.map((i) => features.map((f) => i.features[f])), y = items.map((i) => i.y);

    // 이웃한 1초 줄은 거의 같은 값이라, 구간을 통째로 학습용과 평가용으로 나눈다
    const fewest = Math.min(...info.labels.map((l) => segments.filter((s) => s.label === l).length));
    const k = Math.min(5, fewest), fold = [], rnd = random(7);
    info.labels.forEach((label) => {
      const ids = segments.map((s, i) => i).filter((i) => segments[i].label === label);
      for (let i = ids.length - 1; i > 0; i--) { const j = Math.floor(rnd() * (i + 1)); [ids[i], ids[j]] = [ids[j], ids[i]]; }
      ids.forEach((id, i) => { fold[id] = i % k; });
    });
    const forest = [], single = [], main = features.indexOf(info.main);
    for (let f = 0; f < k; f++) {
      const train = items.map((_, i) => i).filter((i) => fold[items[i].g] !== f);
      const xt = train.map((i) => x[i]), yt = train.map((i) => y[i]);
      const model = await trainForest(xt, yt, classes, () => tick(k + 1));
      const one = trainThreshold(xt.map((r) => [r[main]]), yt, classes);
      items.forEach((item, i) => {
        if (fold[item.g] !== f) return;
        forest[i] = argmax(predict(model, x[i]));
        single[i] = argmax(predict(one, [x[i][main]]));
      });
    }
    const results = { forest: scores(y, forest, classes), threshold: scores(y, single, classes) };
    const rule = items.map((i) => ruleGuess(i.row, target, settings));
    if (rule.every((r) => r >= 0)) results.rule = scores(y, rule, classes);
    const model = await trainForest(x, y, classes, () => tick(k + 1));   // 평가 뒤 전체 데이터로 최종 학습
    const span = items.map((i) => i.features[info.range]);
    return { trees: model.trees, features, usesTime, hours, results,
      range: [span.reduce((a, b) => Math.min(a, b)), span.reduce((a, b) => Math.max(a, b))],
      importance: model.importance, rows: items.length, segments: segments.length,
      days: new Set(items.map((i) => new Date(i.row.time * 1000).toDateString())).size,
      approved: results.forest.balanced >= CFG.minAccuracy };
  }
  async function train(rows, settings, source, progress = () => {}) {
    const targets = {}, missing = [], jobs = [];
    for (const target of Object.keys(TARGETS)) {
      const segments = labeledSegments(rows, target);
      if (readiness(segments, target).ready) jobs.push([target, segments]); else missing.push(target);
    }
    let done = 0;
    for (let j = 0; j < jobs.length; j++) {
      done = 0;
      const tick = (forests) => progress((j + ++done / (forests * CFG.trees)) / jobs.length);
      targets[jobs[j][0]] = await trainTarget(jobs[j][1], jobs[j][0], settings, tick);
    }
    if (!jobs.length) return { model: null, missing };
    return { model: { version: 1, source, id: `web_${Date.now()}`, trainedAt: Date.now(), targets }, missing };
  }

  // ------------------------------------------------------------ 실시간 판단
  class Stabilizer {   // 같은 값이 연속으로 나와야 바꾼다 (출력 떨림 방지)
    constructor() { this.value = null; this.candidate = null; this.count = 0; }
    update(v) {
      if (this.value === null) this.value = v;
      if (v === this.value) { this.candidate = null; this.count = 0; }
      else if (v === this.candidate) this.count++;
      else { this.candidate = v; this.count = 1; }
      if (this.count >= CFG.stableCount) { this.value = v; this.candidate = null; this.count = 0; }
      return this.value;
    }
  }
  function judge(model, target, features, settings) {
    const item = model && model.targets[target], out = { label: "", confidence: 0, used: false, reason: "" };
    if (!item) { out.reason = "학습 전"; return out; }
    if (!features) { out.reason = "측정값 모으는 중"; return out; }
    const chances = predict(item, item.features.map((f) => features[f])), best = argmax(chances);
    out.label = TARGETS[target].labels[best];
    out.confidence = chances[best];
    const value = features[TARGETS[target].range];
    const near = item.hours.some((h) => [0, 1, 23].includes((features.hour - h + 24) % 24));
    if (!item.approved) out.reason = "평가 성능 부족";
    else if (value < item.range[0] - CFG.rangeMargin || value > item.range[1] + CFG.rangeMargin) out.reason = "학습하지 않은 값";
    else if (item.usesTime && !near) out.reason = "학습하지 않은 시간대";
    else if (out.confidence < CFG.minConfidence) out.reason = "확신도 낮음";
    else if (target === "soil" && !calibrated(settings)) out.reason = "센서 보정 필요";
    else out.used = true;
    return out;
  }
  function controlProblem(model, settings) {
    if (!model) return "아직 학습한 모델이 없습니다. 정답을 모아 학습하세요.";
    const { soil, lamp } = model.targets;
    if ((lamp && lamp.approved) || (soil && soil.approved && calibrated(settings))) return "";
    if (soil && soil.approved) return "토양 센서를 먼저 보정하세요.";
    return "모델의 평가 성능이 기준(70%)보다 낮습니다. 데이터를 더 모으세요.";
  }
  class Decider {
    constructor() { this.pin = new Stabilizer(); this.lamp = new Stabilizer(); }
    decide(model, frame, features, settings) {   // 판단할 수 없는 항목은 원본 규칙으로 대신한다
      const soil = judge(model, "soil", features, settings), lamp = judge(model, "lamp", features, settings);
      const map = pinToLabel(settings);
      const pin = soil.used ? +Object.keys(map).find((p) => map[p] === soil.label) : frame.rulePin;
      return { soil, lamp, pin: this.pin.update(pin), lampOn: this.lamp.update(lamp.used ? +(lamp.label === "ON") : frame.ruleLamp) };
    }
  }

  // ------------------------------------------------------------ 규칙과 AI 비교
  /** 지금 모델이 켜진 동안 새로 붙인 라벨만 쓴다. 모델이 본 적 없는 데이터다. */
  function fieldTest(rows, model, target, settings) {
    const info = TARGETS[target];
    const segments = labeledSegments(rows.filter((r) => r.model_id === model.id && r[`ai_${target}`]), target);
    const items = segments.flatMap((s) => s.rows.map((r) => ({ row: r.row, y: info.labels.indexOf(s.label) })));
    if (!items.length) return null;
    const y = items.map((i) => i.y), n = info.labels.length;
    const result = { rows: items.length, segments: segments.length, kinds: new Set(y).size,
      ai: scores(y, items.map((i) => info.labels.indexOf(i.row[`ai_${target}`])), n) };
    const rule = items.map((i) => ruleGuess(i.row, target, settings));
    if (rule.every((r) => r >= 0)) result.rule = scores(y, rule, n);
    return result;
  }

  // ------------------------------------------------------------ CSV (Python 버전과 같은 형식)
  const pad = (n) => String(n).padStart(2, "0");
  function stamp(time) {
    const d = new Date(time * 1000);
    return `${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())} ${pad(d.getHours())}:${pad(d.getMinutes())}:${pad(d.getSeconds())}`;
  }
  const toCsv = (rows) => [COLUMNS.join(","), ...rows.map((r) => COLUMNS.map((c) =>
    c === "timestamp" ? stamp(r.time) : c === "time" ? r.time.toFixed(2) : r[c] ?? "").join(","))].join("\r\n") + "\r\n";
  function fromCsv(text, source) {
    const lines = text.replace(/^\uFEFF/, "").split(/\r?\n/), head = lines[0].split(",");
    if (!["time", "session", "source", "soil", "light", "rule_pin", "rule_lamp", "label_soil"].every((c) => head.includes(c))) return null;
    const rows = [], numeric = ["time", "soil", "light", "soil_pin", "lamp", "rule_pin", "rule_lamp"];
    for (const line of lines.slice(1)) {
      const cells = line.split(",");
      if (cells.length !== head.length) continue;
      const r = Object.fromEntries(head.map((h, i) => [h, cells[i]]));
      const raw = ["time", "soil", "light", "rule_pin", "rule_lamp"].every((c) => r[c] !== "");
      numeric.forEach((c) => { r[c] = Number(r[c]); });
      if (!raw || r.source !== source || !(r.time > 0) || !(r.soil >= 0 && r.soil <= 1023)
        || !(r.light >= 0 && r.light <= 1023) || !PINS.includes(r.rule_pin) || ![0, 1].includes(r.rule_lamp)) continue;
      rows.push(r);
    }
    return rows;
  }

  // ------------------------------------------------------------ 연습용 가상 데이터
  /** AI가 유리하도록 꾸민 상황이다. 여기서 나온 점수는 탐구 결과가 아니다. */
  function practiceData(now = Date.now()) {
    const rnd = random(7), rows = [], hours = [1, 5, 8, 10, 13, 15, 17, 19, 22];
    const between = (a, b) => a + rnd() * (b - a), noise = (s) => (rnd() + rnd() + rnd() - 1.5) * 2 * s;
    const clamp = (v) => Math.round(Math.max(0, Math.min(1023, v)));
    for (let i = 0; i < 54; i++) {
      const state = ["DRY", "OK", "WET"][i % 3];
      const level = between(...{ DRY: [690, 850], OK: [470, 710], WET: [350, 490] }[state]);
      const hour = hours[(Math.floor(i / 3) + i) % 9], start = new Date(now);
      start.setDate(start.getDate() - 7 + Math.floor(i / 9));
      start.setHours(hour, Math.floor(rnd() * 50), 0, 0);
      const scene = ["bright", "dark", "dark", "shadow"][Math.floor(rnd() * 4)];
      const base = scene === "dark" ? between(600, 900) : between(150, 480);
      const need = scene === "dark" && hour >= 7 && hour < 21;
      let ruleLamp = 0;
      for (let s = 0; s < 120; s++) {
        const shade = scene === "shadow" && Math.floor(s / 15) % 4 === 3;
        const light = clamp((shade ? 780 : base) + noise(12)), soil = clamp(level + noise(8));
        ruleLamp = light > 650 ? 1 : light < 550 ? 0 : ruleLamp;
        const rulePin = soil > 900 ? 9 : soil > 600 ? 10 : 11;
        rows.push({ time: start.getTime() / 1000 + s, session: `demo${i}`, source: "demo", soil, light, mode: "R",
          soil_pin: rulePin, lamp: ruleLamp, rule_pin: rulePin, rule_lamp: ruleLamp, model_id: "",
          label_soil: s >= 60 ? state : "", label_lamp: s >= 60 ? (need ? "ON" : "OFF") : "" });
      }
    }
    return rows;
  }

  root.Core = { CFG, TARGETS, KO, encode, encodeMode, encodeOutput, decode, parseFrame, FeatureBuilder, trainForest, predict,
    labeledSegments, readiness, train, Stabilizer, Decider, controlProblem, calibrated, pinToLabel, fieldTest, toCsv, fromCsv, practiceData };
})(typeof window === "undefined" ? globalThis : window);
/* 아두이노 연결(Web Serial)과 가상 보드. 둘은 같은 메시지를 주고받는다. */
(function () {
  "use strict";
  const wait = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

  class BaseBoard {
    constructor(on) { this.on = on; this.number = 0; this.ack = -1; this.connected = false; }
    receive(line) {
      const parts = Core.decode(line);
      if (!parts) return false;
      const frame = Core.parseFrame(parts);
      if (frame) {
        this.connected = true;
        this.on.frame(frame);
        return true;
      }
      if (parts[0] === "K") this.ack = +parts[1];
      else if (parts[0] === "E") this.on.log(`아두이노가 명령을 거부했습니다: ${parts[parts.length - 1]}`);
      else if (parts.includes("TIMEOUT")) this.on.log("AI 명령이 끊겨 아두이노가 규칙 제어로 돌아갔습니다.");
      return parts[0] !== "D";
    }
    next() { this.number = (this.number + 1) % 100000; return this.number; }
    async setMode(mode, confirm = false) {
      const n = this.next();
      await this.send(Core.encodeMode(n, mode));
      for (let i = 0; confirm && this.ack !== n && i < 15; i++) await wait(100);
      return this.ack === n;
    }
    setOutput(pin, lamp) { return this.send(Core.encodeOutput(this.next(), pin, lamp)); }
  }

  class SerialBoard extends BaseBoard {
    static get supported() { return "serial" in navigator; }
    async start() {
      this.port = await navigator.serial.requestPort();   // 사용자가 직접 포트를 고른다
      this.closing = false;
      this.loop = this.run();
    }
    async run() {
      let lastError = "";
      while (!this.closing) {
        try {
          await this.port.open({ baudRate: 9600 });
          if (!lastError) this.on.status("아두이노 응답을 기다리는 중", false);
          await this.read();
        } catch (error) {
          const text = this.explain(error);
          if (!this.closing && (this.connected || text !== lastError)) this.on.log(text);
          if (!this.closing) this.on.status(text, false);
          lastError = text;
        }
        this.connected = false;
        try { await this.port.close(); } catch { /* 이미 닫힘 */ }
        if (!this.closing) await wait(2000);   // 다시 꽂으면 자동으로 이어진다
      }
    }
    explain(error) {
      if (error.message === "SILENT") return "올바른 측정값이 오지 않습니다. smartfarm_ai_compat.ino를 업로드했는지 확인하세요.";
      if (this.connected || error.name === "NetworkError") {
        return this.connected ? "연결이 끊겼습니다. 다시 연결하는 중입니다."
          : "포트를 열 수 없습니다. 케이블을 확인하고 시리얼 모니터나 Python 프로그램을 닫으세요.";
      }
      return `연결 오류: ${error.message}`;
    }
    async read() {
      const decoder = new TextDecoder();
      let buffer = "", lastGood = Date.now(), silent = false;
      this.reader = this.port.readable.getReader();
      const guard = setInterval(() => {
        if (Date.now() - lastGood > 6000) { silent = true; this.reader.cancel().catch(() => {}); }
      }, 1000);
      try {
        for (;;) {
          const { value, done } = await this.reader.read();
          if (done) break;
          buffer += decoder.decode(value, { stream: true });
          const lines = buffer.split("\n");
          buffer = lines.pop().slice(-200);
          for (const line of lines) if (line.trim() && this.receive(line)) lastGood = Date.now();
        }
      } finally {
        clearInterval(guard);
        this.reader.releaseLock();
      }
      if (silent) throw new Error("SILENT");
      if (!this.closing) throw new DOMException("lost", "NetworkError");
    }
    async send(text) {
      if (!this.port || !this.port.writable) return;
      this.queue = (this.queue || Promise.resolve()).then(async () => {
        const writer = this.port.writable.getWriter();
        try { await writer.write(new TextEncoder().encode(text)); } finally { writer.releaseLock(); }
      }).catch(() => {});   // 끊김은 읽기 쪽에서 감지해 다시 연결한다
      return this.queue;
    }
    async stop() {
      this.closing = true;
      if (this.reader) await this.reader.cancel().catch(() => {});
      await this.loop;
    }
  }

  class DemoBoard extends BaseBoard {
    constructor(on) {
      super(on);
      Object.assign(this, { soil: 760, light: 300, mode: "R", soilPin: 0, lamp: 0, ruleLamp: 0, ai: [11, 0],
        count: 0, lastCommand: 0, lastLamp: 0 });
    }
    async start() { this.timer = setInterval(() => this.step(), 1000); this.step(); }
    async stop() { clearInterval(this.timer); }
    async send(text) {
      const p = Core.decode(text);
      this.lastCommand = Date.now();
      if (p[0] === "M") { if (p[2] === "A" && this.mode !== "A") this.ai = [this.soilPin || 11, this.lamp]; this.mode = p[2]; }
      else if (this.mode === "A") this.ai = [+p[2], +p[3]];
      this.apply();
      this.receive(Core.encode(`K,${p[1]}`));
    }
    apply() {
      const rule = [this.rulePin, this.ruleLamp];
      const [pin, lamp] = this.mode === "R" ? rule : this.mode === "A" ? this.ai : [0, 0];
      this.soilPin = pin;
      if (lamp !== this.lamp && (this.mode !== "A" || Date.now() - this.lastLamp >= 3000)) { this.lamp = lamp; this.lastLamp = Date.now(); }
    }
    step() {
      const jitter = (v, s) => Math.max(0, Math.min(1023, Math.round(v + (Math.random() - 0.5) * s)));
      const soil = jitter(this.soil, 14), light = jitter(this.light, 20);
      this.rulePin = soil > 900 ? 9 : soil > 600 ? 10 : 11;
      this.ruleLamp = light > 650 ? 1 : light < 550 ? 0 : this.ruleLamp;
      if (this.mode === "A" && Date.now() - this.lastCommand > 5000) this.mode = "R";
      this.apply();
      this.receive(Core.encode(`D,${this.count++},${Math.round(performance.now())},${soil},${light},${this.mode},${this.soilPin},${this.lamp},${this.rulePin},${this.ruleLamp}`));
    }
  }
  window.SerialBoard = SerialBoard;
  window.DemoBoard = DemoBoard;
})();
/* 화면과 전체 실행 흐름: 측정값 -> 판단 -> 명령 -> 기록 */
(function () {
  "use strict";
  const $ = (id) => document.getElementById(id);
  const { KO, TARGETS, CFG } = Core;
  const MODE = { R: "규칙 제어", A: "AI 제어", S: "모두 끄기" };
  const METHOD = { rule: "원본 규칙", threshold: "학습한 임계값 (센서 1개)", forest: "랜덤 포레스트" };
  const percent = (v) => `${(v * 100).toFixed(1)}%`;

  // ------------------------------------------------------------ 저장소 (실제 데이터만 저장, 데모는 저장하지 않음)
  const store = {
    db: null,
    open() {
      return new Promise((resolve) => {
        try {
          const request = indexedDB.open("smartfarm-ai", 1);
          request.onupgradeneeded = () => {
            request.result.createObjectStore("rows", { autoIncrement: true });
            request.result.createObjectStore("kv");
          };
          request.onsuccess = () => { this.db = request.result; resolve(); };
          request.onerror = () => resolve();
        } catch { resolve(); }
      });
    },
    run(name, mode, work) {
      if (!this.db) return Promise.resolve(undefined);
      return new Promise((resolve, reject) => {
        const tx = this.db.transaction(name, mode), request = work(tx.objectStore(name));
        tx.oncomplete = () => resolve(request && request.result);
        tx.onerror = tx.onabort = () => reject(tx.error);
      });
    },
    add(rows) { return this.run("rows", "readwrite", (s) => { rows.forEach((r) => s.add(r)); }); },
    all() { return this.run("rows", "readonly", (s) => s.getAll()); },
    clear() { return this.run("rows", "readwrite", (s) => s.clear()); },
    get(key) { return this.run("kv", "readonly", (s) => s.get(key)); },
    set(key, value) { return this.run("kv", "readwrite", (s) => s.put(value, key)); },
  };

  const freshSettings = () => ({ dry: null, wet: null, outputs: { 4: "", 9: "", 10: "", 11: "" } });
  let S = null;
  function newState(real) {
    return { real, rows: [], model: null, settings: freshSettings(), history: [], builder: new Core.FeatureBuilder(),
      decider: new Core.Decider(), requested: "R", frame: null, decision: null, online: false, status: "", log: [],
      labels: { soil: ["", 0], lamp: ["", 0] }, saving: true, test: null, busy: false, saveError: "",
      session: `web_${Date.now()}` };
  }
  function log(text) {
    S.log.unshift(`${new Date().toLocaleTimeString("en-GB")}  ${text}`);
    S.log.length = Math.min(S.log.length, 5);
    draw();
  }
  function persist(key, value) {
    if (S.real) store.set(key, value).catch(() => log("브라우저에 저장하지 못했습니다."));
  }

  // ------------------------------------------------------------ 연결
  let board = null;
  function handlers(state) {   // 이전 연결에서 늦게 온 신호는 무시한다
    return {
      frame: (f) => { if (state === S) onFrame(f); },
      log: (t) => { if (state === S) log(t); },
      status: (t, on) => { if (state === S) { S.status = t; S.online = on; draw(); } },
    };
  }
  async function startDemo() {
    S = newState(false);
    S.status = "데모 · 가상 센서";
    board = new DemoBoard(handlers(S));
    board.soil = +$("demoSoil").value;
    board.light = +$("demoLight").value;
    await board.start();
    refreshAll();
  }
  async function connect() {
    const state = newState(true), next = new SerialBoard(handlers(state));
    try {
      state.rows = (await store.all()) || [];
      state.settings = Object.assign(freshSettings(), await store.get("settings"));
      state.model = (await store.get("model")) || null;
    } catch { /* 저장소를 못 쓰면 빈 상태로 시작한다 */ }
    const old = board, demo = S;
    S = state;
    try {
      await next.start();
    } catch (error) {
      S = demo;
      if (error.name !== "NotFoundError") log(`포트를 열지 못했습니다: ${error.message}`);
      return;
    }
    await old.stop();
    board = next;
    if (!store.db) log("이 브라우저에는 기록을 저장할 수 없습니다. 끝내기 전에 CSV를 내려받으세요.");
    refreshAll();
  }
  async function disconnect() {
    $("disconnect").disabled = true;
    if (S.requested === "A" || S.test) {
      S.requested = "R";
      S.test = null;
      await board.setMode("R", true);
    }
    await board.stop();
    $("disconnect").disabled = false;
    await startDemo();
  }

  // ------------------------------------------------------------ 측정값이 올 때마다 (1초 간격)
  function labelOf(target) {
    const [label, until] = S.labels[target], left = (until - Date.now()) / 1000;
    return label && left > 0 ? [label, left] : ["", 0];
  }
  function onFrame(frame) {
    const now = Date.now() / 1000;
    if (S.real && !S.online) { S.status = "아두이노와 연결됨"; S.online = true; log("아두이노와 연결되었습니다."); }
    S.online = true;
    const features = S.builder.add(now, frame.soil, frame.light);
    S.frame = frame;
    S.decision = S.decider.decide(S.model, frame, features, S.settings);
    S.history.push([now, frame.soil, frame.light]);
    if (S.history.length > 600) S.history.shift();
    if (S.test && Date.now() > S.test.until) S.test = null;
    // 명령이 유실되거나 보드가 재시작돼도 다음 측정값에서 다시 맞춘다
    const wanted = S.test ? "A" : S.requested;
    if (frame.mode !== wanted) board.setMode(wanted);
    if (S.test) board.setOutput(...S.test.output);
    else if (wanted === "A") board.setOutput(S.decision.pin, S.decision.lampOn);
    if (S.saving && !S.test) save(now, frame);
    draw();
  }
  function save(now, f) {
    const d = S.decision;
    const row = { time: now, session: S.session, source: S.real ? "real" : "demo", soil: f.soil, light: f.light, mode: f.mode,
      soil_pin: f.soilPin, lamp: f.lamp, rule_pin: f.rulePin, rule_lamp: f.ruleLamp, model_id: S.model ? S.model.id : "",
      ai_soil: d.soil.label, ai_soil_conf: d.soil.confidence.toFixed(3), ai_lamp: d.lamp.label, ai_lamp_conf: d.lamp.confidence.toFixed(3),
      final_pin: d.pin, final_lamp: d.lampOn, label_soil: labelOf("soil")[0], label_lamp: labelOf("lamp")[0] };
    S.rows.push(row);
    if (S.real) store.add([row]).then(() => { S.saveError = ""; }, () => { S.saveError = "저장 공간이 부족합니다. CSV를 내려받으세요."; });
  }
  function setMode(mode) {
    if (mode === "A") {
      const problem = Core.controlProblem(S.model, S.settings);
      if (problem) { notice(problem); return; }
    }
    notice("");
    S.test = null;
    S.requested = mode;
    if (S.online) board.setMode(mode);
    log(`${MODE[mode]} 선택`);
  }

  // ------------------------------------------------------------ 화면
  let noticeTimer;
  function notice(text) {
    clearTimeout(noticeTimer);
    $("notice").textContent = text;
    $("notice").hidden = !text;
    if (text) { $("notice").setAttribute("role", "alert"); noticeTimer = setTimeout(() => notice(""), 8000); }
  }
  const set = (id, text) => { if ($(id).textContent !== text) $(id).textContent = text; };
  function element(tag, text, parent) {
    const e = document.createElement(tag);
    if (text != null) e.textContent = text;
    if (parent) parent.append(e);
    return e;
  }
  function draw() {
    const f = S.frame, d = S.decision, live = S.online && f, settings = S.settings;
    set("status", S.status);
    $("status").className = `status ${live ? "on" : "off"}`;
    $("connect").hidden = S.real;
    $("disconnect").hidden = !S.real;
    $("sliders").hidden = S.real;
    $("practice").hidden = S.real;
    set("soil", live ? String(f.soil) : "-");
    set("light", live ? String(f.light) : "-");
    let index = "보정 전";
    if (live && Core.calibrated(settings)) {
      const v = ((settings.dry - f.soil) / (settings.dry - settings.wet)) * 100;
      index = `상대 습윤 지수 ${Math.round(Math.max(0, Math.min(100, v)))}`;
    }
    set("soilSub", index);
    for (const [target, id] of [["soil", "aiSoil"], ["lamp", "aiLamp"]]) {
      const j = live ? d[target] : { label: "", confidence: 0, used: false, reason: "연결 대기" };
      set(id, j.label ? KO[j.label] : "판단 전");
      $(`${id}Bar`).value = j.confidence;
      set(`${id}Sub`, [j.label && `확신도 ${Math.round(j.confidence * 100)}%`, j.reason && `${j.reason}, 규칙 사용`].filter(Boolean).join(" · "));
    }
    for (const li of $("pins").children) {
      const pin = +li.dataset.pin, high = !!live && (pin === 4 ? f.lamp === 1 : f.soilPin === pin);
      li.classList.toggle("high", high);
      li.lastElementChild.textContent = live ? (high ? "HIGH" : "LOW") : "-";
      li.title = settings.outputs[pin] || "장치 확인 안 됨";
    }
    set("ruleText", live ? `원본 규칙이라면 ${f.rulePin}번 HIGH, 4번 ${f.ruleLamp ? "HIGH" : "LOW"}` : "");
    document.querySelectorAll("[data-mode]").forEach((b) => b.setAttribute("aria-pressed", b.dataset.mode === S.requested));
    set("modeText", !live ? "" : S.test ? "배선 확인 중" : f.mode === "R" ? "AI 판단은 화면에만 표시됩니다." : `아두이노 현재 모드: ${MODE[f.mode]}`);
    const end = S.history.slice(-10), stuck = [];
    if (end.length === 10) [["토양 수분", 1], ["조도", 2]].forEach(([n, i]) => {
      if (end.every((h) => h[i] <= 3) || end.every((h) => h[i] >= 1020)) stuck.push(n);
    });
    if (live && stuck.length) set("modeText", `${stuck.join(", ")} 값이 끝값에 붙어 있습니다. 배선을 확인하세요.`);

    for (const [target, id] of [["soil", "recSoil"], ["lamp", "recLamp"]]) {
      const [label, left] = labelOf(target), on = label && live && S.saving;
      $(id).className = on ? "rec on" : "rec";
      set(id, on ? `'${KO[label]}' 기록 중, ${Math.ceil(left)}초 남음` : "기록하지 않음");
      document.querySelectorAll(`[data-label="${target}"] button`).forEach((b) => b.setAttribute("aria-pressed", !!on && b.dataset.value === label));
    }
    set("saved", S.saveError || `${S.rows.length.toLocaleString()}줄 ${S.saving ? "기록 중" : "(멈춤)"}`);
    set("save", S.saving ? "기록 멈추기" : "기록 시작");
    set("saveNote", S.real ? "이 브라우저에 저장됩니다. 가끔 CSV로 내려받아 두세요. Python 버전과 형식이 같습니다."
      : "데모 기록은 저장되지 않으며 페이지를 닫으면 사라집니다.");
    set("modelText", S.model ? `모델 준비됨 (${new Date(S.model.trainedAt).toLocaleString("ko-KR")} 학습)${S.real ? "" : " · 가상 데이터"}` : "아직 학습한 모델이 없습니다.");
    ["train", "practice", "recount", "clear", "import", "runCompare"].forEach((id) => { $(id).disabled = S.busy; });
    let text = `마른 흙: ${settings.dry ?? "미측정"}   젖은 흙: ${settings.wet ?? "미측정"}`;
    const map = Core.pinToLabel(settings);
    if (map) {
      text += `\n값이 높을수록 ${settings.dry > settings.wet ? "건조" : "습함"}\n9번 ${KO[map[9]]}, 10번 적정, 11번 ${KO[map[11]]}`;
      if (Math.max(settings.dry, settings.wet) <= 900 || Math.min(settings.dry, settings.wet) > 600) text += "\n이 센서 범위에서는 원본 규칙의 세 단계가 모두 나오지 않습니다.";
    } else text += "\n두 값을 모두 저장해야 토양 AI 제어를 쓸 수 있습니다.";
    set("calibration", text);
    const items = S.log.map((t) => { const li = document.createElement("li"); li.textContent = t; return li; });
    $("log").replaceChildren(...items);
    charts.forEach((c) => c.draw());
  }

  class Chart {
    constructor(id, column, color, lines) {
      Object.assign(this, { canvas: $(id), column, color, lines, mouse: null });
      this.canvas.addEventListener("pointermove", (e) => { this.mouse = e.offsetX; this.draw(); });
      this.canvas.addEventListener("pointerleave", () => { this.mouse = null; this.draw(); });
    }
    draw() {
      const c = this.canvas, w = c.clientWidth, h = c.clientHeight, ratio = window.devicePixelRatio || 1;
      if (!w) return;
      if (c.width !== Math.round(w * ratio) || c.height !== Math.round(h * ratio)) { c.width = Math.round(w * ratio); c.height = Math.round(h * ratio); }
      const g = c.getContext("2d"), css = getComputedStyle(document.documentElement), color = (n) => css.getPropertyValue(n).trim();
      const left = 40, right = w - 8, top = 10, bottom = h - 22, y = (v) => bottom - (v / 1023) * (bottom - top);
      g.setTransform(ratio, 0, 0, ratio, 0, 0);
      g.clearRect(0, 0, w, h);
      g.font = `12px ${getComputedStyle(document.body).fontFamily}`;
      g.textBaseline = "middle";
      const line = (x1, y1, x2, y2) => { g.beginPath(); g.moveTo(x1, y1); g.lineTo(x2, y2); g.stroke(); };
      g.lineWidth = 1; g.strokeStyle = color("--line"); g.fillStyle = color("--muted"); g.textAlign = "right";
      for (const v of [0, 500, 1000]) { line(left, y(v), right, y(v)); g.fillText(v, left - 6, y(v)); }
      g.strokeStyle = color("--muted"); g.setLineDash([4, 4]);
      for (const v of this.lines) line(left, y(v), right, y(v));
      g.setLineDash([]);
      const p = S.history;
      if (p.length < 2) { g.textAlign = "center"; g.fillText("측정값을 기다리는 중", (left + right) / 2, (top + bottom) / 2); return; }
      const end = p[p.length - 1][0], span = Math.max(60, end - p[0][0]), x = (t) => right - ((end - t) / span) * (right - left);
      g.textAlign = "left"; g.fillText(`${Math.round(span / 60)}분 전`, left, bottom + 13);
      g.textAlign = "right"; g.fillText("지금", right, bottom + 13);
      g.strokeStyle = color(this.color); g.lineWidth = 2; g.lineJoin = "round"; g.beginPath();
      p.forEach((r, i) => { if (!i || r[0] - p[i - 1][0] > 5) g.moveTo(x(r[0]), y(r[this.column])); else g.lineTo(x(r[0]), y(r[this.column])); });
      g.stroke();
      if (this.mouse === null) return;
      const near = p.reduce((a, b) => (Math.abs(x(b[0]) - this.mouse) < Math.abs(x(a[0]) - this.mouse) ? b : a));
      const nx = x(near[0]), ny = y(near[this.column]);
      g.strokeStyle = color("--muted"); g.lineWidth = 1; line(nx, top, nx, bottom);
      g.fillStyle = color(this.color); g.beginPath(); g.arc(nx, ny, 5, 0, 7); g.fill();
      const label = `${new Date(near[0] * 1000).toLocaleTimeString("en-GB")}  ${near[this.column]}`;
      const width = g.measureText(label).width + 14, bx = nx > (left + right) / 2 ? nx - width - 10 : nx + 10;
      g.fillStyle = color("--ink"); g.fillRect(bx, top, width, 24);
      g.fillStyle = color("--surface"); g.textAlign = "left"; g.fillText(label, bx + 7, top + 12);
    }
  }
  const charts = [new Chart("soilChart", 1, "--soil", [600, 900]), new Chart("lightChart", 2, "--light", [550, 650])];

  // ------------------------------------------------------------ 표
  function table(target, caption, head, rows, best = -1) {
    element("caption", caption, target);
    const tr = element("tr", null, element("thead", null, target));
    head.forEach((h) => element("th", h, tr).setAttribute("scope", "col"));
    const body = element("tbody", null, target);
    rows.forEach((cells, i) => {
      const line = element("tr", null, body);
      if (i === best) line.className = "best";
      cells.forEach((c, k) => { const cell = element(k ? "td" : "th", c, line); if (!k) cell.setAttribute("scope", "row"); });
    });
  }
  function addTable(box, ...args) {
    const wrap = element("div", null, box);
    wrap.className = "tableWrap";
    table(element("table", null, wrap), ...args);
  }
  function showCounts() {
    $("counts").replaceChildren();
    const rows = [];
    for (const [target, info] of Object.entries(TARGETS)) {
      const { counts } = Core.readiness(Core.labeledSegments(S.rows, target), target);
      counts.forEach((c) => rows.push([`${info.name} ${KO[c.label]}`, c.rows, c.segments,
        c.rows >= CFG.minRows && c.segments >= CFG.minSegments ? "충분" : "부족"]));
    }
    table($("counts"), "모은 정답", ["종류", "줄", "구간", "상태"], rows);
  }
  function resultTables(box, model) {
    for (const [target, item] of Object.entries(model.targets)) {
      const keys = Object.keys(METHOD).filter((k) => item.results[k]);
      const values = keys.map((k) => item.results[k].balanced), top = Math.max(...values);
      addTable(box, `${TARGETS[target].name} 교차검증`, ["방식", "정확도", "균형 정확도"],
        keys.map((k) => [METHOD[k], percent(item.results[k].accuracy), percent(item.results[k].balanced)]), values.indexOf(top));
      const notes = [];
      if (item.results.forest.balanced < top || values.filter((v) => v === top).length > 1) notes.push("이 데이터에서는 랜덤 포레스트가 더 낫다고 할 수 없습니다.");
      if (!item.results.rule) notes.push("토양 센서를 보정하면 원본 규칙과도 비교합니다.");
      if (!item.approved) notes.push("기준(70%)보다 낮아 AI 제어에는 쓰지 않습니다.");
      if (item.days < 2) notes.push("하루치 데이터라 다른 날의 성능은 알 수 없습니다.");
      if (notes.length) element("p", notes.join(" "), box).className = "sub";
    }
  }
  const demoNote = (box) => { if (!S.real) element("p", "가상 데이터로 낸 연습 점수입니다. 탐구 결과로 쓰지 마세요.", box).className = "sub"; };

  async function train() {
    const state = S, box = $("trainResult");
    state.busy = true;
    box.replaceChildren();
    $("progress").hidden = false;
    draw();
    try {
      const { model, missing } = await Core.train(state.rows, state.settings, state.real ? "real" : "demo", (v) => { $("progress").value = v; });
      if (state !== S) return;
      missing.forEach((t) => element("p", `${TARGETS[t].name}: 정답이 부족해 학습하지 않았습니다.`, box));
      if (model) {
        S.model = model;
        S.decider = new Core.Decider();
        persist("model", model);
        if (S.requested === "A" && Core.controlProblem(model, S.settings)) setMode("R");
        demoNote(box);
        resultTables(box, model);
        log("학습을 마쳤습니다.");
      }
      showCounts();
    } catch (error) {
      element("p", `학습 중 오류가 났습니다: ${error.message}`, box);
    } finally {
      state.busy = false;
      $("progress").hidden = true;
      draw();
    }
  }
  function compare() {
    const box = $("compareResult");
    box.replaceChildren();
    if (!S.model) { element("p", "먼저 학습하세요.", box); return; }
    demoNote(box);
    resultTables(box, S.model);
    element("h3", "학습 뒤에 새로 붙인 정답으로 채점", box);
    element("p", "모델이 본 적 없는 데이터라 가장 믿을 만한 비교입니다.", box);
    for (const [target, info] of Object.entries(TARGETS)) {
      const r = Core.fieldTest(S.rows, S.model, target, S.settings);
      if (!r) { element("p", `${info.name}: 새 정답이 없습니다.`, box); continue; }
      const rows = [];
      if (r.rule) rows.push([METHOD.rule, percent(r.rule.accuracy), percent(r.rule.balanced)]);
      rows.push(["AI 판단", percent(r.ai.accuracy), percent(r.ai.balanced)]);
      addTable(box, `${info.name} (${r.rows}줄, ${r.segments}구간)`, ["방식", "정확도", "균형 정확도"], rows);
      if (r.segments < 6 || r.kinds < info.labels.length) element("p", "아직 결론을 내기에는 정답이 적습니다.", box).className = "sub";
    }
  }
  function buildWiring() {
    $("wiring").replaceChildren(...[9, 10, 11, 4].map((pin) => {
      const line = document.createElement("div"), button = element("button", `${pin}번 켜 보기`, line), input = element("input", null, line);
      button.onclick = () => {
        if (!S.online) { notice("연결된 뒤에 확인할 수 있습니다."); return; }
        S.test = { output: pin === 4 ? [11, 1] : [pin, 0], until: Date.now() + 6000 };
        log(pin === 4 ? "4번 핀을 켭니다. 11번도 함께 켜집니다." : `${pin}번 핀을 켭니다.`);
      };
      input.value = S.settings.outputs[pin] || "";
      input.placeholder = "확인한 장치 (예: 빨간 LED)";
      input.setAttribute("aria-label", `${pin}번 핀에 연결된 장치`);
      input.maxLength = 40;
      input.onchange = () => { S.settings.outputs[pin] = input.value.trim(); persist("settings", S.settings); };
      return line;
    }));
  }
  function refreshAll() {
    $("trainResult").replaceChildren();
    $("compareResult").replaceChildren(element("p", "학습한 뒤에 원본 규칙과 AI를 같은 정답으로 채점합니다."));
    buildWiring();
    showCounts();
    draw();
  }

  // ------------------------------------------------------------ 버튼
  const tabs = [...document.querySelectorAll("[role=tab]")];
  function openTab(tab) {
    tabs.forEach((t) => {
      const on = t === tab;
      t.setAttribute("aria-selected", on);
      t.tabIndex = on ? 0 : -1;
      $(t.getAttribute("aria-controls")).hidden = !on;
    });
    if (tab.id === "t-learn") showCounts();
  }
  tabs.forEach((t, i) => {
    t.onclick = () => openTab(t);
    t.onkeydown = (e) => {
      const move = { ArrowRight: 1, ArrowLeft: -1 }[e.key];
      if (move) { const next = tabs[(i + move + tabs.length) % tabs.length]; openTab(next); next.focus(); }
    };
  });
  document.querySelectorAll("[data-mode]").forEach((b) => { b.onclick = () => setMode(b.dataset.mode); });
  document.querySelectorAll("[data-label] button").forEach((b) => {
    b.onclick = () => {
      if (b.dataset.value && (!S.online || !S.saving)) { notice(S.saving ? "연결된 뒤에 기록할 수 있습니다." : "기록 시작을 먼저 누르세요."); return; }
      S.labels[b.parentElement.dataset.label] = [b.dataset.value, Date.now() + CFG.labelSeconds * 1000];
      draw();
    };
  });
  document.querySelectorAll("[data-calibrate]").forEach((b) => {
    b.onclick = () => {
      const now = Date.now() / 1000, v = S.history.filter((h) => now - h[0] <= 15).slice(-10).map((h) => h[1]);
      if (!S.online || v.length < 10) { notice("측정값이 10개 이상 모인 뒤 다시 누르세요."); return; }
      if (Math.max(...v) - Math.min(...v) > 60) { notice("측정값이 흔들립니다. 센서를 고정하고 잠시 뒤 다시 누르세요."); return; }
      S.settings[b.dataset.calibrate] = Math.round(v.reduce((a, c) => a + c, 0) / v.length);
      persist("settings", S.settings);
      if (S.settings.dry != null && S.settings.wet != null && !Core.calibrated(S.settings)) notice("마른 흙과 젖은 흙의 차이가 너무 작습니다. 센서 연결을 확인하세요.");
      if (S.requested === "A" && Core.controlProblem(S.model, S.settings)) setMode("R");
      log(`${b.dataset.calibrate === "dry" ? "마른" : "젖은"} 흙 기준값 저장: ${S.settings[b.dataset.calibrate]}`);
    };
  });
  $("save").onclick = () => { S.saving = !S.saving; draw(); };
  $("export").onclick = () => {
    const link = document.createElement("a");
    link.href = URL.createObjectURL(new Blob([Core.toCsv(S.rows)], { type: "text/csv" }));
    link.download = S.real ? "sensor_data.csv" : "demo_sensor_data.csv";
    link.click();
    setTimeout(() => URL.revokeObjectURL(link.href), 1000);
  };
  $("import").onclick = () => $("file").click();
  $("file").onchange = async () => {
    const file = $("file").files[0], state = S;
    $("file").value = "";
    if (!file) return;
    const rows = Core.fromCsv(await file.text(), state.real ? "real" : "demo");
    if (state !== S) return;
    if (!rows) { notice("이 프로그램에서 만든 CSV가 아닙니다."); return; }
    const known = new Set(S.rows.map((r) => `${r.session}/${r.time.toFixed(2)}`));
    const fresh = rows.filter((r) => !known.has(`${r.session}/${r.time.toFixed(2)}`));
    S.rows = S.rows.concat(fresh);
    if (S.real) store.add(fresh).catch(() => log("불러온 기록을 저장하지 못했습니다."));
    log(`${fresh.length}줄을 불러왔습니다.${rows.length ? "" : S.real ? " 가상 데이터는 실제 기록에 넣을 수 없습니다." : " 실제 기록은 보드를 연결한 뒤 불러오세요."}`);
    showCounts();
  };
  $("clear").onclick = () => {
    if (!confirm(`기록 ${S.rows.length.toLocaleString()}줄을 모두 지울까요? 되돌릴 수 없습니다. 모델과 보정값은 남습니다.`)) return;
    S.rows = [];
    if (S.real) store.clear().catch(() => log("저장된 기록을 지우지 못했습니다."));
    showCounts();
    draw();
  };
  $("recount").onclick = showCounts;
  $("train").onclick = train;
  $("runCompare").onclick = compare;
  $("practice").onclick = () => {
    S.rows = S.rows.filter((r) => !/^demo\d/.test(r.session)).concat(Core.practiceData());
    S.settings.dry = 850;
    S.settings.wet = 350;
    log("연습 데이터를 넣었습니다. 이제 학습하기를 누르세요.");
    showCounts();
  };
  for (const [id, key] of [["demoSoil", "soil"], ["demoLight", "light"]]) $(id).oninput = () => { if (!S.real) board[key] = +$(id).value; };
  $("connect").onclick = () => {
    if (!SerialBoard.supported) { notice("이 브라우저는 USB 연결을 지원하지 않습니다. PC의 Chrome이나 Edge에서 여세요."); return; }
    connect();
  };
  $("disconnect").onclick = disconnect;
  addEventListener("resize", () => charts.forEach((c) => c.draw()));
  addEventListener("beforeunload", (e) => { if (S.real && S.requested === "A") e.preventDefault(); });

  store.open().then(startDemo);
})();
