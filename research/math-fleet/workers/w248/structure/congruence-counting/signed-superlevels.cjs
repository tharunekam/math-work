'use strict';

const fs = require('node:fs');

function bezout(a, b) {
  if (b === 0) return [a, 1, 0];
  const [g, x, y] = bezout(b, a % b);
  return [g, y, x - Math.floor(a / b) * y];
}

// Write each physical matrix as T^phase times a section over a signed primitive row.
// Right multiplication commutes with the left T action, so each edge has one voltage.
function signedDistances(n) {
  const mod = x => ((x % n) + n) % n;
  const index = new Int32Array(n * n).fill(-1);
  const sections = [];
  for (let c = 0; c < n; c++) {
    for (let d = 0; d < n; d++) {
      const [g, x, y] = bezout(c, d);
      const [h, z] = bezout(g, n);
      if (h !== 1) continue;
      const a = mod(y * z), b = mod(-x * z);
      if (mod(a * d - b * c) !== 1) throw Error('invalid section');
      index[c * n + d] = sections.length;
      sections.push([a, b, c, d]);
    }
  }
  function locate(a, b, c, d) {
    const row = index[mod(c) * n + mod(d)];
    const [x, y] = sections[row];
    return [row, mod(x * b - y * a)];
  }
  const edges = sections.map(([a, b, c, d]) => [
    [b, -a, d, -c], [-b, a, -d, c], [a, a + b, c, c + d], [a, b - a, c, d - c]
  ].map(v => locate(...v)));
  const size = sections.length * n, queue = new Uint32Array(size);
  const depth = new Int16Array(size).fill(-1);
  const [row, phase] = locate(1, 0, 0, 1);
  queue[0] = row * n + phase;
  depth[queue[0]] = 0;
  let end = 1, diameter = 0;
  for (let read = 0; read < end; read++) {
    const id = queue[read], t = id % n, next = depth[id] + 1;
    for (const [target, shift] of edges[Math.floor(id / n)]) {
      const neighbor = n * target + ((t + shift) % n);
      if (depth[neighbor] >= 0) continue;
      depth[neighbor] = next;
      queue[end++] = neighbor;
      diameter = Math.max(diameter, next);
    }
  }
  if (end !== size) throw Error('incomplete physical group');
  return {depth, diameter, sections};
}


// Preserve complete physical layers, not just their two row marginals.
function upperLayers(n, expected, limit) {
  const {depth,diameter,sections}=signedDistances(n);
  const rank=Array(diameter+1).fill(0);
  for (const h of depth) rank[h]++;
  if (JSON.stringify(rank)!==JSON.stringify(expected)) throw Error('coefficient mismatch '+n);
  let j=diameter, count=rank[j];
  while (j>6 && count+rank[j-1]<=limit) count+=rank[--j];
  const selected=[];
  for (let i=0;i<sections.length;i++) {
    const [a,b,c,d]=sections[i];
    for (let t=0;t<n;t++) {
      const h=depth[i*n+t];
      if (h>=j) selected.push([h,(a+t*c)%n,(b+t*d)%n,c,d]);
    }
  }
  if (selected.length!==count) throw Error('superlevel count');
  return {n,rank,j,selected};
}
const rows=fs.readFileSync(process.argv[2],'utf8').trim().split(/\r?\n/).slice(1);
for (const row of rows) {
  const [n,...expected]=row.split(',').map(Number);
  if (n>=4 && n<=99) console.log(JSON.stringify(upperLayers(n,expected,1600)));
}
