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

function packedSearch(matrix,table,pivot,length,vertex) {
  function visit(left,u,used,reversePath) {
    const row = Number((matrix >> BigInt(22*u)) & 2097151n);
    if (left === 0) return (row & (1 << pivot)) ? [pivot,...reversePath] : null;
    const reach = Number((table >> BigInt(21*left)) & 2097151n);
    let possible = row & reach & ~used;
    while (possible) {
      const rest = possible & (possible-1);
      const v = 31-Math.clz32(possible-rest);
      const found = visit(left-1,v,used|(1 << v),[v,...reversePath]);
      if (found) return found;
      possible = rest;
    }
    return null;
  }
  return visit(length,vertex,1 << vertex,[vertex]);
}

function ordinarySearch(lists,layers,pivot,length,vertex) {
  const visited = [vertex];
  function visit(left,u) {
    if (left === 0) return lists[u].includes(pivot) ? [pivot,...visited.slice().reverse()] : null;
    for (const v of lists[u]) {
      if (v === pivot || visited.includes(v) || !(layers[left] & (1 << v))) continue;
      visited.push(v);
      const back = visit(left-1,v);
      visited.pop();
      if (back) return back;
    }
    return null;
  }
  return visit(length,vertex);
}

function auditPaths(data,start=0,stop=data.rows.length) {
  const counts = {distance:data.distance,start,stop,graphs:0,queries:0,found8:0,found16:0};
  for (let i = start; i < stop; i++) {
    const [n,edges,pivot] = data.rows[i];
    const lists = Array.from({length:n},()=>[]);
    for (const [u,v] of edges) { lists[u].push(v); lists[v].push(u); }
    for (const neighbors of lists) neighbors.sort((u,v)=>u-v);
    const rows = lists.map(neighbors=>neighbors.reduce((mask,v)=>mask | (1 << v),0));
    const matrix = packedMatrix(rows);
    const depth = n < 16 ? 6 : 14;
    const ordinary = [1 << pivot];
    let table = 1n << BigInt(pivot), frontier = 1 << pivot;
    for (let k=1; k<=depth; k++) {
      ordinary.push(referenceStep(rows, ordinary[k-1]) & ~(1 << pivot));
      frontier = packedStep(matrix,frontier) & ~(1 << pivot);
      table |= BigInt(frontier) << BigInt(21*k);
    }
    for (let v=0; v<n; v++) {
      if (v === pivot || rows[pivot] & (1 << v)) continue;
      for (const length of [6,14]) {
        if (length>depth) continue;
        const a=ordinarySearch(lists,ordinary,pivot,length,v), b=packedSearch(matrix,table,pivot,length,v);
        if (a===null ? b!==null : b===null || a.length!==b.length || a.some((x,j)=>x!==b[j])) {
          throw Error("first simple path mismatch at distance " + data.distance + ", row " + i + ", vertex " + v);
        }
        counts.queries++;
        if (a) counts["found"+(length+2)]++;
      }
    }
    counts.graphs++;
  }
  return counts;
}

const dir = process.argv[2];
if (!dir) throw Error("usage: node audit_bit_search.mjs <worker-directory>");
const expected = JSON.parse(readFileSync(join(dir,"checker","bit-search.json"),"utf8")).numerical_replay;
const totals = {graphs:0, queries:0, found8:0, found16:0};
for (const metadata of expected.cases) {
  const file=join(dir,"search","certificates","near-distance"+metadata.distance+".json.gz");
  const data=JSON.parse(gunzipSync(readFileSync(file)));
  const result=auditPaths(data);
  if(Object.keys(result).some(k=>result[k]!==metadata[k])) throw Error("independent path replay differs");
  for(const k of Object.keys(totals)) totals[k]+=result[k];
  console.log(JSON.stringify(result));
}
if(Object.keys(totals).some(k=>totals[k]!==expected.totals[k])) throw Error("path replay total differs");
console.log(JSON.stringify({totals,discrepancies:0}));
