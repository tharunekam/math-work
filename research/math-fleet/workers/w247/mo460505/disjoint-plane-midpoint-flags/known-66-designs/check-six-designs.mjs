function countDesign(blocks) {
  const n = blocks.length;
  if (n !== 143) throw Error("Expected 143 blocks");
  const seen = new Set();
  const pencils = Array(66).fill(0n);
  const adjacency = Array(n).fill(0n);
  const meet = Array.from({ length: n }, () => Array(n).fill(-1));
  const bits = Array.from({ length: n }, (_, i) => 1n << BigInt(i));
  const incidence = Array.from({ length: 66 }, () => []);
  for (const [i, block] of blocks.entries()) {
    if (block.length !== 6 || new Set(block).size !== 6) throw Error("Malformed block");
    for (const [j, x] of block.entries()) {
      if (!Number.isInteger(x) || x < 0 || x > 65) throw Error("Point out of range");
      for (const y of block.slice(0, j)) {
        const key = 66 * Math.min(x, y) + Math.max(x, y);
        if (seen.has(key)) throw Error("Repeated pair");
        seen.add(key);
      }
      for (const h of incidence[x]) {
        meet[i][h] = x;
        adjacency[i] |= bits[h];
        adjacency[h] |= bits[i];
      }
      incidence[x].push(i);
      pencils[x] |= bits[i];
    }
  }
  if (seen.size !== 2145 || !incidence.every(star => star.length === 13)) {
    throw Error("Incomplete incidence structure");
  }
  let total = 0;
  for (let i = 3; i < n; ++i) {
    for (let j = 2; j < i; ++j) {
      const x = meet[i][j];
      if (x < 0) continue;
      for (let k = 1; k < j; ++k) {
        const y = meet[i][k], z = meet[j][k];
        if (y < 0 || z < 0 || x === y) continue;
        const forbidden = pencils[x] | pencils[y] | pencils[z];
        let fourth = adjacency[i] & adjacency[j] & adjacency[k] & (bits[k] - 1n) & ~forbidden;
        while (fourth) {
          ++total;
          fourth &= fourth - 1n;
        }
      }
    }
  }
  return total;
}
function developBarker(bases) {
  const blocks = [];
  for (let h = 0; h < 13; ++h) for (const b of bases) {
    blocks.push(b.map(x => x === 65 ? 65 : (x + 5 * h) % 65));
  }
  return blocks;
}
function developBHR(bases) {
  const unique = new Map();
  for (let g = 0; g < 20; ++g) for (const b of bases) {
    const block = b.map(x => {
      if (x === 65) return 65;
      if (x >= 60) return 60 + (x - 60 + g) % 5;
      const row = Math.floor(x / 20);
      const parity = (Math.floor((x % 20) / 10) + Math.floor(g / 10)) % 2;
      return 20 * row + 10 * parity + (x % 10 + g) % 10;
    }).sort((a, b) => a - b);
    unique.set(block.join(","), block);
  }
  return [...unique.values()];
}
function checkBarkerIsomorphism(barker, zagreb) {
  const pi = [2, 4, 3, 1, 0];
  const f = x => x === 65 ? 0 : 1 + 13 * pi[x % 5] + (4 * Math.floor(x / 5)) % 13;
  const label = b => [...b].sort((a, b) => a - b).join(",");
  if (new Set(Array.from({length: 66}, (_, x) => f(x))).size !== 66) throw Error("Point map");
  const target = new Set(zagreb.map(label));
  if (!barker.every(b => target.has(label(b.map(f))))) throw Error("Block image");
}
function sixSets(s) {
  return [...s.matchAll(/\[\s*\d+(?:\s*,\s*\d+){5}\s*\]/g)].map(m => JSON.parse(m[0]));
}
function extractZagreb(s) {
  const groups = s.split(/\bblocks\s*:=/).slice(1);
  return groups.map(g => sixSets(g.split("isBinary")[0]).map(b => b.map(x => x - 1)));
}
function extractBarker(s) {
  return sixSets(s.split("def BIBD_66_6_1():")[1].split(/\ndef /)[0]);
}
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";

const cache = process.argv[2];
async function input(name, url) {
  if (cache) return readFile(cache + "/" + name, "utf8");
  const response = await fetch(url);
  if (!response.ok) throw Error(response.status + " " + url);
  return response.text();
}
const research = "https://raw.githubusercontent.com/tharunekam/math-work/";
const dir = "/research/math-fleet/workers/w247/mo460505/new-direction-designs/";
const [zagrebText, sageText, a4Text, kleinText] = await Promise.all([
  input("2-66-6-1.des", "https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-66-6-1.des"),
  input("database.py", "https://raw.githubusercontent.com/sagemath/sage/8c9249af83a5625d04deba682e7771ba2937b55c/src/sage/combinat/designs/database.py"),
  input("direction-design-1.json", research + "5366b9b666e8815e1d928aafb95e41ac335fb44e" + dir + "direction-design-1.json"),
  input("klein-four-design.json", research + "716ab566413798d740b4ed23d75e708379764ec8" + dir + "klein-four-design.json")
]);
const zagreb = extractZagreb(zagrebText);
const barker = developBarker(extractBarker(sageText));
// Banakh--Hetman--Ravsky, arXiv:2507.16009v5, Example 3.1.
// Add 0, 20, or 40 to the primed coordinates. The five-point orbit starts at 60.
const bhr = developBHR([[0,2,13,37,51,52],[0,5,10,15,60,65],[0,6,12,32,39,40],[0,21,22,38,43,55],[0,25,34,41,54,57],[2,3,21,33,49,60],[6,9,22,41,52,60],[20,22,24,26,28,65],[20,25,30,35,60,61],[40,42,44,46,48,65],[40,45,50,55,60,62]]);
const keys = ["Zagreb 1", "Zagreb 2", "Zagreb 3", "BHR", "W247 A4", "W247 V4", "Barker"];
const newTables = [JSON.parse(a4Text), JSON.parse(kleinText)];
const objects = [...zagreb, bhr, ...newTables.map(d => d.blocks), barker];
export { objects, newTables };
const counts = objects.map(countDesign);
assert.deepEqual(counts, [53053, 52884, 53729, 51680, 52032, 51460, 53729]);
checkBarkerIsomorphism(barker, zagreb[2]);
for (const [i, count] of counts.entries()) console.log(keys[i] + " " + count);
console.log("Barker -> Zagreb 3: all 143 blocks mapped bijectively.");
