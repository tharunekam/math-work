import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { join } from "node:path";

const width = 21;
const all = (1 << width) - 1;
const broadcast = ((1n << 462n) - 1n) / ((1n << 22n) - 1n);
const gather = ((1n << 441n) - 1n) / ((1n << 21n) - 1n);
const lowLanes = BigInt(all) * broadcast;
const highLanes = (1n << 21n) * broadcast;

function packedMatrix(rows) {
  let packed = 0n;
  for (let i = rows.length - 1; i >= 0; i--) packed = (packed << 22n) | BigInt(rows[i]);
  return packed;
}

function packedStep(matrix, frontier) {
  const hits = matrix & (BigInt(frontier) * broadcast);
  const flags = ((hits + lowLanes) & highLanes) >> 21n;
  return Number(((flags * gather) >> 420n) & BigInt(all));
}

function referenceStep(rows, frontier) {
  let result = 0;
  for (let u = 0; u < rows.length; u++)
    if (rows[u] & frontier) result |= 1 << u;
  return result;
}

function auditArchive(data) {
  const result = {distance:data.distance, originalRows:data.rows.length, layers:0, vertexComparisons:0, edges:0};
  for (const [n, edges, pivot] of data.rows) {
    if (n < 2 || n > width || pivot < 0 || pivot >= n) throw Error("invalid order or pivot");
    const rows = Array(n).fill(0);
    for (const [u,v] of edges) {
      if (u === v || u < 0 || v < 0 || u >= n || v >= n || (rows[u] & (1 << v))) throw Error("invalid graph edge");
      rows[u] |= 1 << v;
      rows[v] |= 1 << u;
    }
    const matrix = packedMatrix(rows);
    const block = all ^ (1 << pivot);
    let frontier = 1 << pivot;
    const depth = n < 16 ? 6 : 14;
    for (let k = 0; k < depth; k++) {
      const expected = referenceStep(rows, frontier);
      const actual = packedStep(matrix, frontier);
      if (actual !== expected) throw Error("neighborhood mismatch");
      frontier = actual & block;
    }
    result.layers += depth;
    result.vertexComparisons += depth*n;
    result.edges += edges.length;
  }
  return result;
}

function auditSmall() {
  let graphs = 0, frontiers = 0;
  for (let n = 1; n <= 5; n++) {
    for (let graph = 0; graph < 2 ** (n*(n-1)/2); graph++) {
      const rows = Array(n).fill(0);
      for (let v = 1; v < n; v++) for (let u = 0; u < v; u++) {
        if ((graph >> (v*(v-1)/2 + u)) & 1) {
          rows[u] |= 1 << v;
          rows[v] |= 1 << u;
        }
      }
      const packed = packedMatrix(rows);
      for (let frontier = 0; frontier < (1 << n); frontier++)
        if (packedStep(packed, frontier) !== referenceStep(rows, frontier)) throw Error("small-graph mismatch");
      graphs++;
      frontiers += 1 << n;
    }
  }
  return {graphs,frontiers};
}

function matrixFromTriangle(order,graph) {
  let result=0n;
  for(let v=1;v<order;v++) {
    const row=(graph >> BigInt(v*(v-1)/2)) & ((1n << BigInt(v))-1n);
    const column=(row * gather) & broadcast;
    result |= (row << BigInt(22*v)) | (column << BigInt(v));
  }
  return result;
}

function support(mask) {
  const result=[];
  while(mask) {
    const rest=mask & (mask-1);
    result.push(31-Math.clz32(mask-rest));
    mask=rest;
  }
  return result;
}

function checkTriangular(data) {
  const counts={distance:data.distance,graphs:0,rowMasks:0,edges:0,possibleEdges:0};
  for(const [n,edges] of data.rows) {
    const rows=Array.from({length:n},()=>[]);
    let triangular=0n;
    for(const [u,v] of edges) {
      const a=Math.max(u,v), b=Math.min(u,v);
      triangular |= 1n << BigInt(a*(a-1)/2+b);
      rows[u].push(v); rows[v].push(u);
    }
    const matrix=matrixFromTriangle(n,triangular);
    const reference=packedMatrix(rows.map(ns=>ns.reduce((mask,v)=>mask | (1 << v),0)));
    if(matrix!==reference)throw Error("packed triangular matrix differs");
    for(let u=0;u<n;u++) {
      const actual=support(Number((matrix >> BigInt(22*u)) & 2097151n)), wanted=rows[u].sort((a,b)=>a-b);
      if(actual.length!==wanted.length || actual.some((v,i)=>v!==wanted[i]))throw Error("ordered neighbor support differs");
    }
    counts.graphs++; counts.rowMasks+=n; counts.edges+=edges.length; counts.possibleEdges+=n*(n-1)/2;
  }
  return counts;
}

const dir=process.argv[2];
if(!dir)throw Error("usage: node audit_bit_triangle.mjs <worker-directory>");
const expected=JSON.parse(readFileSync(join(dir,"checker","bit-triangle.json"),"utf8")).numerical_replay;
let singles=0, complete=0;
for(let n=1;n<=21;n++) {
  for(let v=1;v<n;v++)for(let u=0;u<v;u++) {
    const rows=Array(n).fill(0);rows[u] = 1 << v;rows[v] = 1 << u;
    if(matrixFromTriangle(n,1n << BigInt(v*(v-1)/2+u))!==packedMatrix(rows))throw Error("single-edge matrix differs");
    singles++;
  }
  const allEdges=(1n << BigInt(n*(n-1)/2))-1n;
  const rows=Array.from({length:n},(_,u)=>((1 << n)-1) ^ (1 << u));
  if(matrixFromTriangle(n,allEdges)!==packedMatrix(rows))throw Error("complete matrix differs");
  complete++;
}
if(singles!==expected.all_single_edge_graphs_at_every_order_1_to_21 || complete!==expected.all_complete_graphs_at_every_order_1_to_21)throw Error("basis coverage differs");
for(const item of expected.cases) {
  const path=join(dir,"search","certificates","near-distance"+item.distance+".json.gz");
  const actual=checkTriangular(JSON.parse(gunzipSync(readFileSync(path))));
  if(Object.keys(actual).some(k=>actual[k]!==item[k]))throw Error("certificate neighborhood replay differs");
  console.log(JSON.stringify(actual));
}
