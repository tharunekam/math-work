"use strict";

const {cornerOptions}=require("./dynamic_corners.cjs");
const {makeCornerFilter} = require("./corner_repair_filter.cjs");

// Complete DFS for a specified set of movable rectangles. The first uncovered
// cell in row-major order must be the top-left corner of the tile covering it.
function prepareRepair(side, labels, original, options={}) {
  const preferred=new Map((options.preferred??[]).map(p=>[p.k,p]));
  const words = Math.ceil(side / 32);
  let cells = new Uint32Array(side * words);
  const byLabel = new Set(labels), used = new Set();
  for (let y = 0; y < side; y++)
    for (let x = 0; x < side; x++) cells[y * words + (x >>> 5)] |= 1 << (x & 31);
  const masks = new Map();
  function columnMask(x, width) {
    const key = x * (side + 1) + width;
    if (masks.has(key)) return masks.get(key);
    const out = [];
    for (let k = x >>> 5; k <= (x + width - 1) >>> 5; k++) {
      let mask = 0;
      for (let i = Math.max(x, 32 * k); i < Math.min(x + width, 32 * k + 32); i++) mask |= 1 << (i & 31);
      out.push([k, mask >>> 0]);
    }
    masks.set(key, out);
    return out;
  }
  function fits(x, y, w, h) {
    if (x < 0 || y < 0 || x + w > side || y + h > side) return false;
    const m = columnMask(x, w);
    for (let j = y; j < y + h; j++) for (const [word, mask] of m)
      if ((mask & ~cells[j * words + word]) !== 0) return false;
    return true;
  }
  function flip(x, y, w, h) {
    const m = columnMask(x, w);
    for (let j = y; j < y + h; j++) for (const [word, mask] of m) cells[j * words + word] ^= mask;
  }
  if (byLabel.size !== labels.length || labels.reduce((a, k) => a + k * (k + 1), 0) !== side * side)
    throw Error("Invalid label inventory");
  for (const r of original) {
    const {k, x, y, width, height} = r;
    if (!byLabel.has(k) || used.has(k) || Math.min(width, height) !== k || Math.max(width, height) !== k + 1 ||
        !fits(x, y, width, height)) throw Error("Invalid fixed tile");
    used.add(k); flip(x, y, width, height);
  }
  const initialFree = cells;
  const byOriginal = new Map(original.map(p => [p.k, p]));
  return function searchSubset(removed) {
    cells = initialFree.slice();
    for (const k of removed) {
      const p = byOriginal.get(k);
      if (!p) throw Error("Unknown movable label " + k);
      flip(p.x, p.y, p.width, p.height);
    }
    const placed = [];
    const remaining = labels.filter(k => !used.has(k) || removed.has(k)).sort((a, b) => b - a);
    if (remaining.length > 32) throw Error("Local repair has more than 32 movable labels");
    let nodes = 0, limited=false, dead=0, forced=0;
    function search(unused, start) {
      if(nodes >= (options.budget??Infinity)){limited=true;return false;}
      nodes++;
      let index = start;
      while (index < cells.length && cells[index] === 0) index++;
      if (index === cells.length) return unused === 0;
      if (unused === 0) return false;
      if(options.dynamicCorners){
        const choices=cornerOptions(side,words,cells,remaining,unused,fits,preferred);
        if(!choices.length)dead++;
        if(choices.length===1)forced++;
        for(const {bit,k,x,y,width,height} of choices){
          flip(x,y,width,height);placed.push({k,x,y,width,height});
          if(search(unused^bit,0))return true;
          placed.pop();flip(x,y,width,height);
          if(limited)return false;
        }
        return false;
      }
      const x = 32 * (index % words) + 31 - Math.clz32(cells[index] & -cells[index]);
      const y = Math.floor(index / words);
      for (let bits = unused; bits; bits &= bits - 1) {
        const b = bits & -bits, k = remaining[31 - Math.clz32(b)];
        for (let rot = 0; rot < 2; rot++) {
          const width = k + rot, height = k + 1 - rot;
          if (!fits(x, y, width, height)) continue;
          flip(x, y, width, height);
          placed.push({k, x, y, width, height});
          if (search(unused ^ b, index)) return true;
          placed.pop();
          flip(x, y, width, height);
          if(limited)return false;
        }
      }
      return false;
    }
    const ok = search(2 ** remaining.length - 1, 0);
    return {nodes, limited, dead, forced, witness: ok ? [...original.filter(p => !removed.has(p.k)), ...placed] : null};
  };
}

function exactRepair(side, labels, fixed) {
  return prepareRepair(side, labels, fixed)(new Set());
}

function choose(n, r) {
  let z = 1;
  for (let i = 1; i <= r; i++) z = Math.round(z * (n - i + 1) / i);
  return z;
}

// The gap audit enumerates all fitting labels and all available area subset
// sums. Each obstructed connected gap needs at least one neighboring tile moved.
function enumerate(row, audit, radius) {
  if (audit.first_mask !== row.first_mask || radius < 0 || radius > row.pieces.length)
    throw Error("Invalid case or radius");
  const gaps = audit.components.filter(g => !g.area_possible);
  if (gaps.length > 25) throw Error("Too many gap constraints for the subset bound");
  const original = [...row.pieces].sort((a, b) => a.k - b.k);
  const cover = original.map(p => gaps.reduce((s, g, i) => s | (g.neighboring_labels.includes(p.k) ? 1 << i : 0), 0));
  const suffix = Array(original.length + 1).fill(0);
  for (let i = original.length - 1; i >= 0; i--) suffix[i] = suffix[i + 1] | cover[i];
  const complete = (1 << gaps.length) - 1, minimum = new Int8Array(complete + 1);
  function need(g) {
    if (!g) return 0;
    if (minimum[g]) return minimum[g];
    const one = g & -g;
    let best = 100;
    for (const c of cover) if (c & one) best = Math.min(best, 1 + need(g & ~c));
    return minimum[g] = best;
  }
  const solve = prepareRepair(row.side, row.tiles, original);
  const corner = makeCornerFilter(row);
  const removed = new Set(), possible = choose(original.length, radius);
  let tested = 0, geometric = 0, nodes = 0, witness = null, chosen = null;
  function visit(start, left, uncovered) {
    if ((uncovered & ~suffix[start]) || need(uncovered) > left) return false;
    if (!left) {
      tested++;
      if (!corner.permits(removed)) return false;
      geometric++;
      const r = solve(removed);
      nodes += r.nodes;
      if (r.witness) {
        chosen = [...removed]; witness = r.witness; return true;
      }
      return false;
    }
    for (let i = start; i <= original.length - left; i++) {
      removed.add(original[i].k);
      if (visit(i + 1, left - 1, uncovered & ~cover[i])) return true;
      removed.delete(original[i].k);
    }
    return false;
  }
  const found = visit(0, radius, complete);
  return {first_mask: row.first_mask, radius, placed: original.length, total_subsets: possible,
    tested_after_contact: tested, exact_geometry_cases: geometric, corner_rules: corner.rules,
    rejected_by_corner: tested - geometric, rejected_by_contact: found ? null : possible - tested,
    exact_search_nodes: nodes, complete: !found, witness, removed_for_witness: chosen};
}

function validate(side, labels, placement) {
  const cells = new Uint8Array(side * side), seen = new Set();
  for (const p of placement) {
    if (seen.has(p.k) || !labels.includes(p.k) || Math.min(p.width, p.height) !== p.k ||
        Math.max(p.width, p.height) !== p.k + 1 || p.x < 0 || p.y < 0 || p.x + p.width > side || p.y + p.height > side)
      throw Error("Bad witness");
    seen.add(p.k);
    for (let y = p.y; y < p.y + p.height; y++)
      for (let x = p.x; x < p.x + p.width; x++) if (cells[y * side + x]++) throw Error("Overlap in witness");
  }
  if (seen.size !== labels.length || cells.some(c => c !== 1)) throw Error("Incomplete witness");
}

function controls(cases) {
  let checked = 0;
  for (const item of cases) {
    const board = item.first_square;
    const pieces = board.coordinates.map(([k,x,y,width,height]) => ({k,x,y,width,height}));
    const labels = pieces.map(p => p.k);
    for (let i = 0; i < pieces.length; i++) for (let j = i; j < pieces.length; j++) {
      const found = exactRepair(board.side, labels, pieces.filter((_, k) => k !== i && k !== j));
      if (!found.witness) throw Error("The known one- or two-tile repair was missed");
      validate(board.side, labels, found.witness); checked++;
    }
  }
  return checked;
}
module.exports = {prepareRepair, exactRepair, enumerate, controls, validate};
if (require.main === module) {
  const fs = require("node:fs");
  const [seedFile, gapFile, casesFile, caseIndex, radius] = process.argv.slice(2);
  const read = file => JSON.parse(fs.readFileSync(file, "utf8"));
  const n = controls(read(casesFile).cases), i = Number(caseIndex);
  const row = read(seedFile).results[i];
  const result = enumerate(row, read(gapFile).results[i], Number(radius));
  if (result.witness) validate(row.side, row.tiles, result.witness);
  console.log(JSON.stringify({controls: n, result}));
}
