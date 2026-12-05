// Generate exact affine-window certificates on the two halves of a finite interval.
// All mask operations are on at most 30 bits. The cover and its checker use integer arithmetic.
import { createHash } from "node:crypto";
import { createWriteStream, writeFileSync } from "node:fs";
import { once } from "node:events";
import { createGzip } from "node:zlib";
import { pipeline } from "node:stream/promises";

const windows = [[4, 3], [12, 8], [18, 11], [24, 14]];
const smallBounds = [0, 1, 2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 9, 10, 10, 11];
const bit = (i) => 2 ** i;

function size(x) {
  x -= (x >>> 1) & 0x55555555;
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function catalogue(half, minimum) {
  const bounds = [...smallBounds];
  for (let n = bounds.length; n <= half; n++) {
    bounds[n] = Math.min(...smallBounds.slice(1).map((cap, i) => cap + bounds[n-i-1]));
  }
  const triples = Array.from({length: half}, (_, i) =>
    Array.from({length: Math.floor(i/3)}, (_, j) =>
      [1, 2, 3].reduce((mask, k) => mask + bit(i-k*(j+1)), 0)));
  const words = [];
  let visited = 0;
  function visit(i, mask, need) {
    visited++;
    if (need > bounds[half-i]) return;
    if (i === half) {
      words.push(mask);
      return;
    }
    visit(i+1, mask, need);
    if (!triples[i].some(t => (t & mask) === t)) {
      visit(i+1, mask + bit(i), Math.max(0, need-1));
    }
  }
  visit(0, 0, minimum);
  words.sort((a, b) => a-b);
  return {words, visited};
}

function geometry(half) {
  const cells = [];
  for (const [width, bound] of windows) {
    for (let step = 1; (width-1)*step < 2*half; step++) {
      for (let start = 0; start+(width-1)*step < 2*half; start++) {
        let left = 0, right = 0;
        for (let j = 0; j < width; j++) {
          const i = start+j*step;
          if (i < half) left += bit(i);
          else right += bit(i-half);
        }
        if (right) cells.push({left, right, bound, start, step, width});
      }
    }
  }
  return cells;
}

function construct(half, upper, cells, mask) {
  const limit = upper-size(mask);
  const full = bit(half)-1;
  const best = new Map();
  for (const [index, cell] of cells.entries()) {
    const cap = cell.bound-size(cell.left & mask);
    if (cap >= size(cell.right)) continue;
    const previous = best.get(cell.right);
    if (!previous || cap < previous.cap) best.set(cell.right, {bits:cell.right, cap, index});
  }
  const active = [...best.values()];
  function visit(yes, no) {
    let free = full & ~(yes | no), forced = 0;
    const mandatory = [], choices = [];
    for (const row of active) {
      const cap = row.cap-size(row.bits & yes);
      if (cap < 0) return [0, row.index];
      const sites = row.bits & free;
      if (cap === 0) {
        if (sites & ~forced) {
          forced |= sites;
          mandatory.push(row.index);
        }
      } else if (cap < size(sites)) {
        choices.push({bits: sites, cap, index: row.index});
      }
    }
    free &= ~forced;
    let uncovered = free, allowance = size(yes);
    const proof = [...mandatory];
    while (allowance+size(uncovered) > limit) {
      let winner, bestScore = 0;
      for (const row of choices) {
        const overlap = size(row.bits & uncovered), gain = overlap-row.cap;
        if (gain <= 0) continue;
        const score = 100*gain+overlap;
        if (score > bestScore) { bestScore=score; winner=row; }
      }
      if (!winner) break;
      uncovered &= ~winner.bits;
      allowance += winner.cap;
      proof.push(winner.index);
    }
    if (allowance+size(uncovered) <= limit) return [1, ...proof];
    if (!free) throw new Error("Uncovered integral extension of "+mask);
    const scores = Array(half).fill(0);
    for (const row of choices) {
      const eligible = row.bits & free, count = size(eligible);
      if (count <= row.cap) continue;
      for (let v=eligible; v; v &= v-1) {
        const j = 31-Math.clz32(v & -v);
        scores[j] += (count-row.cap)/(count*row.cap*row.cap);
      }
    }
    let j = 31-Math.clz32(free & -free);
    for (let v=free; v; v &= v-1) {
      const i = 31-Math.clz32(v & -v);
      if (scores[i] > scores[j]) j=i;
    }
    return [2, j, visit(yes | bit(j), no), visit(yes, no | bit(j))];
  }
  return visit(0, 0);
}

function replay(half, upper, cells, mask, tree) {
  const full = bit(half)-1;
  let leaves=0, nodes=0;
  function visit(yes,no,t) {
    nodes++;
    if (t[0] === 2) {
      const [,j,on,off]=t;
      if (!Number.isInteger(j) || j<0 || j>=half || ((yes|no)&bit(j))) throw new Error("Invalid split");
      visit(yes | bit(j),no,on);
      visit(yes,no | bit(j),off);
      return;
    }
    let charge=0, union=0;
    for (const id of t.slice(1)) {
      const row=cells[id];
      let fixed=0;
      for (let j=0; j<row.width; j++) {
        const i=row.start+j*row.step;
        fixed+=Number(i<half ? (mask & bit(i))!==0 : (yes & bit(i-half))!==0);
      }
      charge+=row.bound-fixed;
      union |= row.right;
    }
    if (t[0]===0) {
      if (t.length!==2 || charge>=0) throw new Error("Invalid conflict");
    } else if (t[0]!==1 || size(mask)+size(yes)+size(full & ~(yes|no|union))+charge>upper) {
      throw new Error("Invalid cover");
    }
    leaves++;
  }
  visit(0,0,tree);
  return {leaves,nodes};
}

const [widthArg, upperArg, stem] = process.argv.slice(2);
const width = Number(widthArg), upper = Number(upperArg), half = width/2;
if (!stem || !Number.isInteger(half) || half<4 || half>30 || !Number.isInteger(upper)) {
  throw new Error("Usage: node solve.mjs EVEN_WIDTH UPPER OUTPUT_STEM");
}
const {words,visited} = catalogue(half,Math.floor(upper/2)+1);
const cells = geometry(half);
const tape = createGzip({level: 6});
const archive = pipeline(tape,createWriteStream(stem+".jsonl.gz"));
const hash = createHash("sha256");
const populations = {};
let nodes=0, leaves=0, largest=0;
for (const mask of words) {
  const tree=construct(half,upper,cells,mask);
  const checked=replay(half,upper,cells,mask,tree);
  nodes+=checked.nodes; leaves+=checked.leaves; largest=Math.max(largest,checked.nodes);
  populations[size(mask)]=(populations[size(mask)]||0)+1;
  const line=JSON.stringify([mask,tree])+"\n";
  hash.update(line);
  if (!tape.write(line)) await once(tape,"drain");
}
tape.end();
await archive;
const receipt={width,upper,halves:populations,total:words.length,classification_nodes:visited,
  physical_rows:cells.length,nodes,leaves,largest,raw_sha256:hash.digest("hex")};
writeFileSync(stem+".json",JSON.stringify(receipt,null,2)+"\n");
console.log(JSON.stringify(receipt));
