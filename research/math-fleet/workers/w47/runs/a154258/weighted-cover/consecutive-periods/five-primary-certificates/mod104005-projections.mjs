import {readFileSync} from "node:fs";

const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url)));
const fields = read("../doubled-prime-power-towers.json").joint.find(row => row.q === 5).ps;
const baseline = read("mod55-projections.json");
const receipt = read("receipt.json");
const width = 125, sites = width * width;
const scale = 1n << 72n, mass = 945152969694934163780n;
if (fields.slice(0, 4).join(",") !== "5,11,31,61" ||
    fields.length !== 20 || receipt.max_conditional_625 !== 42 || 5n * mass <= scale)
  throw Error("input catalogue or mass inconsistent");

function support(lower) {
  const den = 15625n * scale;
  return Number((25n * (mass * 15625n + BigInt(lower - 5286) * scale) + den - 1n) / den);
}

function phase(h, g) {
  const outcomes = [];
  if (h % 3 === 0 && g % 3 === 0) return {h, g, outcomes};
  const base = baseline[6 * h + g];
  if (base.h !== h || base.g !== g) throw Error("phase ordering");
  if (!base.r.includes(6)) return {h, g, outcomes};

  const tables = [], counts = [], small = [];
  for (const field of fields) {
    const p = BigInt(field), fib = [0n, 1n], values = new Map();
    const ids = new Uint16Array(sites);
    for (let k = 2; k < 12 * width; k++) fib.push((fib[k - 2] + fib[k - 1]) % p);
    const squares = Array.from({length: width}, (_, j) => fib[2*g + 12*j] ** 2n % p);
    for (let i = 0; i < width; i++) for (let j = 0; j < width; j++) {
      const x = (fib[2*h + 12*i] + squares[j]) % p;
      if (!values.has(x)) values.set(x, values.size);
      ids[i * width + j] = values.get(x);
    }
    tables.push(ids);
    counts.push(new Uint16Array(values.size));
    if (small.length < 4) small.push(values);
  }

  function minimum(start, initial) {
    let best = sites;
    function visit(index, live) {
      if (live.length === 0) { best = 0; return; }
      const caps = [];
      for (let f = index; f < fields.length; f++) {
        const freq = counts[f];
        freq.fill(0);
        let peak = 0;
        for (const site of live) peak = Math.max(peak, ++freq[tables[f][site]]);
        caps.push(peak);
      }
      const bound = caps.reduce((a,b) => a + b, 0);
      if (live.length - bound >= best) return;
      if (index === 6) { best = live.length - bound; return; }
      const tail = bound - caps[0], choices = [];
      counts[index].forEach((hits, id) => {
        if (hits > 0 && live.length - hits - tail < best) choices.push([hits,id]);
      });
      choices.sort((a,b) => b[0] - a[0]);
      for (const [hits,id] of choices) {
        if (live.length - hits - tail >= best) break;
        visit(index + 1, live.filter(site => tables[index][site] !== id));
      }
    }
    visit(start, initial);
    return best;
  }

  const all = Uint16Array.from({length: sites}, (_,i) => i);
  const condition = (live, f, n) => {
    const id = small[f].get(BigInt(n) % BigInt(fields[f]));
    return live.filter(site => tables[f][site] !== id);
  };
  for (let r = 0; r < 55; r++) {
    if (base.r[r] !== 6) continue;
    const first = condition(condition(all, 0, r), 1, r);
    for (let k = 0; k < 31; k++) {
      const n31 = r + 55*k, live = condition(first, 2, n31);
      const low = minimum(3, live);
      const record = {n31, low, support: support(low)};
      if (record.support === 6) {
        record.n61 = [];
        for (let w = 0; w < 61; w++) {
          const n61 = n31 + 1705*w;
          const improved = minimum(4, condition(live, 3, n61));
          if (support(improved) < 6) throw Error("inconsistent support");
          if (support(improved) === 6) record.n61.push([n61, improved]);
        }
      }
      outcomes.push(record);
    }
  }
  return {h,g,outcomes};
}
const start = Number(process.argv[2] ?? 0), end = Number(process.argv[3] ?? 36);
for (let i = start; i < end; i++) console.log(JSON.stringify(phase(Math.floor(i / 6), i % 6)));
