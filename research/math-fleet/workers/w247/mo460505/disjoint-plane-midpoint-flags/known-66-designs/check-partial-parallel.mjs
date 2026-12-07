import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {objects, newTables} from "./check-six-designs.mjs";

function enumerateDisjoint(blocks) {
  const masks = blocks.map(block => block.reduce((m, p) => m | (1n << BigInt(p)), 0n));
  const disjoint = masks.map(a => masks.map(b => (a & b) === 0n));
  const levels = [1], path = [], maxima = [];
  let best = 0;
  function extend(pool) {
    for (const [j, v] of pool.entries()) {
      path.push(v);
      const k = path.length;
      levels[k] = (levels[k] || 0) + 1;
      if (k >= best) {
        if (k > best) {best = k; maxima.length = 0;}
        maxima.push([...path]);
      }
      const next = [];
      for (let t = j + 1; t < pool.length; ++t) {
        if (disjoint[v][pool[t]]) next.push(pool[t]);
      }
      if (next.length) extend(next);
      path.pop();
    }
  }
  extend(blocks.map((_, i) => i));
  return {levels, maxima};
}
function exactCovers(blocks) {
  const stars = Array.from({length: 66}, () => []);
  const masks = blocks.map((block, i) => {
    let m = 0n;
    for (const p of block) {m |= 1n << BigInt(p); stars[p].push(i);}
    return m;
  });
  const full = (1n << 66n) - 1n;
  function cover(used) {
    if (used === full) return 1;
    let choices;
    for (let p = 0; p < 66; ++p) {
      if (used & (1n << BigInt(p))) continue;
      const available = stars[p].filter(i => (used & masks[i]) === 0n);
      if (available.length === 0) return 0;
      if (!choices || available.length < choices.length) choices = available;
    }
    return choices.reduce((count, i) => count + cover(used | masks[i]), 0);
  }
  return cover(0n);
}
function maximumOrbits(design, maxima) {
  const key = b => [...b].sort((u, v) => u - v).join(",");
  const blockIndex = new Map(design.blocks.map((b, j) => [key(b), j]));
  const gens = design.generators.map(p => design.blocks.map(b => blockIndex.get(key(b.map(x => p[x])))));
  const index = new Map(maxima.map((c, j) => [key(c), j])), seen = new Set(), answer = [];
  for (const [j, c] of maxima.entries()) {
    if (seen.has(j)) continue;
    const orbit = [j];
    seen.add(j);
    for (let k = 0; k < orbit.length; ++k) for (const g of gens) {
      const next = index.get(key(maxima[orbit[k]].map(v => g[v])));
      if (next === undefined) throw Error("Generator lost a maximum partial class");
      if (!seen.has(next)) {seen.add(next); orbit.push(next);}
    }
    const covered = new Set(c.flatMap(i => design.blocks[i]));
    const meetHoles = Array(7).fill(0);
    for (const b of design.blocks) ++meetHoles[b.filter(p => !covered.has(p)).length];
    answer.push({size: orbit.length, representative: c, meetHoles});
  }
  return answer;
}

const receipt = JSON.parse(await readFile(new URL("./partial-parallel-classes.json", import.meta.url), "utf8"));
const q = [53053, 52884, 53729, 51680, 52032, 51460];
for (const [i, blocks] of objects.slice(0, 6).entries()) {
  const {levels, maxima} = enumerateDisjoint(blocks);
  assert.deepEqual(levels, receipt.sizeCounts[i]);
  assert.equal(exactCovers(blocks), 0);
  assert.equal(levels[4], q[i] + 148720);
  if (i >= 4) assert.deepEqual(maximumOrbits(newTables[i - 4], maxima), receipt.maximumOrbits[receipt.labels[i]]);
  console.log(receipt.labels[i], levels.join(" "), "full classes = 0");
}
