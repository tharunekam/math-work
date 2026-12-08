// Enumerate the large blocks of a pair-covered linear family on Fin 13.
// Vertex 12 lies outside their support. Each block of size s replaces
// binom(s, 2) pairs, and therefore costs binom(s, 2) - 1 lines.
import { createHash } from 'node:crypto';

const order = 12;
const maxLoss = 23;
const pointMask = (1 << order) - 1;
const bitCount = Array.from({ length: 1 << 13 }, (_, m) => {
  let n = 0;
  for (; m; m &= m - 1) n++;
  return n;
});

function bitIndices(mask) {
  const sites = [];
  for (let i = 0; mask; i++, mask >>>= 1) {
    if (mask & 1) sites.push(i);
  }
  return sites;
}

function extensions(blocks) {
  const support = blocks.reduce((a, b) => a | b, 0);
  const siteCount = 32 - Math.clz32(support);
  const cost = blocks.reduce((a, m) => {
    const n = bitCount[m];
    return a + n * (n - 1) / 2 - 1;
  }, 0);
  const minimum = Math.max(3, ...blocks.map(m => bitCount[m]));
  const types = new Map();
  for (let v = 0; v < siteCount; v++) {
    let type = 0;
    blocks.forEach((block, i) => { if (block & (1 << v)) type |= 1 << i; });
    if (!types.has(type)) types.set(type, v);
  }
  const representatives = [...types];
  const output = [];
  function choose(start, usedTypes, mask, points) {
    for (let size = Math.max(minimum, points); size <= 3; size++) {
      const added = size - points;
      if (siteCount + added <= order && cost + size * (size - 1) / 2 - 1 <= maxLoss) {
        output.push([...blocks, mask | (((1 << added) - 1) << siteCount)]);
      }
    }
    if (points === 3) return;
    for (let j = start; j < representatives.length; j++) {
      const [type, v] = representatives[j];
      if (!(type & usedTypes)) choose(j + 1, usedTypes | type, mask | (1 << v), points + 1);
    }
  }
  choose(0, 0, 0, 0);
  return output;
}

function refinementRanks(keys) {
  const values = [...new Set(keys)].sort();
  return keys.map(k => values.indexOf(k));
}

function canonical(blocks) {
  const supports = blocks.map(bitIndices);
  const width = 32 - Math.clz32(blocks.reduce((a, b) => a | b, 0));
  const inc = Array.from({ length: width }, (_, v) =>
    blocks.flatMap((m, i) => m & (1 << v) ? [i] : []));
  let blockColors = blocks.map(() => 0);
  let vertexColors = inc.map(() => 0);
  let previous = -1;
  function signature(color, adjacent) {
    return color + ':' + adjacent.sort((a, b) => a - b).join(',');
  }
  while (true) {
    blockColors = refinementRanks(supports.map((s, i) =>
      signature(blockColors[i], s.map(v => vertexColors[v]))));
    vertexColors = refinementRanks(inc.map((s, v) =>
      signature(vertexColors[v], s.map(i => blockColors[i]))));
    const count = new Set(blockColors).size + new Set(vertexColors).size;
    if (count === previous) break;
    previous = count;
  }
  const groups = [...new Set(blockColors)].sort((a, b) => a - b).map(color =>
    blockColors.flatMap((c, i) => c === color ? [i] : []));
  let best = null;
  let witness = null;
  function visit(g, tuple) {
    if (g === groups.length) {
      const signatures = inc.map(m => tuple.reduce((sig, i, j) =>
        m.includes(i) ? sig | 1 << j : sig, 0)).sort((a, b) => a - b);
      const key = String.fromCharCode(...signatures);
      if (best === null || key < best) {
        best = key;
        witness = tuple.map((_, i) => signatures.reduce((acc, sig, v) =>
          sig & (1 << i) ? acc | 1 << v : acc, 0));
      }
      return;
    }
    function order(rest, prefix) {
      if (!rest.length) {
        visit(g + 1, [...tuple, ...prefix]);
        return;
      }
      rest.forEach((x, i) => order(rest.filter((_, t) => t !== i), [...prefix, x]));
    }
    order(groups[g], []);
  }
  visit(0, []);
  return [best, witness];
}

function complete(blocks) {
  const lines = blocks.slice();
  for (let i = 0; i < 13; i++) for (let j = 0; j < i; j++) {
    const pair = (1 << i) | (1 << j);
    if (blocks.every(m => (m & pair) !== pair)) lines.push(pair);
  }
  return lines.sort((a, b) => a - b);
}

// Branch on one uncolored line with maximum saturation and remaining degree.
// Renaming as-yet unused colors makes one new color sufficient at each node.
function coloring(lines, maximum) {
  const n = lines.length;
  const adjacent = lines.map((a, i) =>
    lines.flatMap((b, j) => i !== j && (a & b) ? [j] : []));
  const colors = Array(n).fill(-1);
  function search(left, used) {
    if (!left) return true;
    let best = -1, bestScore = -1, blocked = 0;
    for (let i = 0; i < n; i++) {
      if (colors[i] >= 0) continue;
      let missing = 0, uncolored = 0;
      for (const j of adjacent[i]) {
        if (colors[j] < 0) uncolored++;
        else missing |= 1 << colors[j];
      }
      if (missing === (1 << maximum) - 1) return false;
      const score = bitCount[missing] * 256 + uncolored;
      if (score > bestScore) [best, bestScore, blocked] = [i, score, missing];
    }
    for (let c = 0; c < Math.min(used + 1, maximum); c++) {
      if (blocked & 1 << c) continue;
      colors[best] = c;
      if (search(left - 1, Math.max(c + 1, used))) return true;
      colors[best] = -1;
    }
    return false;
  }
  if (!search(n, 0)) return null;
  for (let i = 0; i < n; i++) for (const j of adjacent[i]) {
    if (colors[i] === colors[j]) throw Error('invalid coloring');
  }
  return colors;
}


import { createReadStream, openSync, closeSync, writeSync } from 'node:fs';
import { createInterface } from 'node:readline';
const [mode, nRaw, file, outFile] = process.argv.slice(2);
const n = Number(nRaw);
const input = createInterface({input:createReadStream(file),crlfDelay:Infinity});
const fd=openSync(outFile,'w');
let pending='', parents=0, result=0, critical=0, colorCounts={};
function line(value) {
  pending+=value+'\n';
  if(pending.length>131072){ writeSync(fd,pending);pending=''; }
}
for await(const row of input) {
  const blocks=row ? row.split(',').map(Number) : [];
  parents++;
  if(mode==='extend'){
    for(const child of extensions(blocks)) {
      const union=child.reduce((a,b)=>a|b,0);
      if(bitCount[union]+3*(11-n)<12)continue;
      const [key,model]=canonical(child);
      line(model.join(','));
      result++;
    }
  }else if(mode==='check'){
    if(blocks.reduce((a,b)=>a|b,0)!==pointMask || coloring(blocks,5))continue;
    const minimal=blocks.every((_,i)=>coloring(blocks.filter((_,j)=>j!==i),5));
    const full=complete(blocks), cert=coloring(full,13);
    if(!cert)throw Error(JSON.stringify(blocks));
    const used=Math.max(...cert)+1; colorCounts[used]=(colorCounts[used]??0)+1;
    if(minimal)critical++;
    line(JSON.stringify({blocks,critical:minimal,colors:cert}));result++;
  }else throw Error(mode);
}
writeSync(fd,pending);closeSync(fd);
console.log(JSON.stringify({mode,n,parents,result,critical,colorCounts}));
