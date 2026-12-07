import {readFileSync} from "node:fs";
import {axisFinite} from "./polygon-shared.mjs";

const canonical = a => [...new Set(a)].sort((x,y)=>x-y);
const key = a => canonical(a).join(",");
const equal = (a,b) => a.length === b.length && a.every((x,i)=>x===b[i]);
function requireTest(ok, message) { if (!ok) throw Error(message); }

function rowUnions(options) {
  const rows = new Map(options.map(s => [key(s.novel),s.novel]));
  const unions = new Map([["",[]]]);
  for (const row of rows.values()) {
    const newUnions = [];
    for (const base of unions.values()) {
      const merged = canonical([...base,...row]);
      if (merged.length <= 7) newUnions.push(merged);
    }
    for (const row of newUnions) unions.set(key(row),row);
  }
  return {unions, rowCount:rows.size};
}

// A coloring gives an upper bound for every clique even if this graph has
// edges outside an actual geometric configuration. At a split either all
// vertices avoid the named pin, or all others are neighbours of the pin.
function verifyProof(graph, vertices, k, proof, stats, depth=0) {
  if (proof.colors !== undefined) {
    requireTest(Array.isArray(proof.colors) && proof.colors.length===vertices.length,
                "color list length");
    requireTest(proof.colors.every(c => Number.isInteger(c) && c>=0 && c<k),
                "color outside bound");
    for(let i=0;i<vertices.length;i++) for(let j=0;j<i;j++)
      requireTest(proof.colors[i]!==proof.colors[j] || !graph[vertices[i]][vertices[j]],
                  "adjacent vertices have the same color");
    stats.colorings++;
    return;
  }
  const v = proof.pin;
  requireTest(k>0 && vertices.includes(v), "invalid split");
  stats.splits++;
  stats.depth=Math.max(stats.depth,depth+1);
  const others=vertices.filter(q=>q!==v);
  verifyProof(graph,others,k,proof.excluded,stats,depth+1);
  verifyProof(graph,others.filter(q=>graph[v][q]),k-1,proof.included,stats,depth+1);
}

export function verifyOne(model, table) {
  const K=table.limit, options=model.options;
  const {unions,rowCount}=rowUnions(options);
  requireTest(unions.size===table.charts.length, "incomplete row-union census");
  const reflected=new Set();
  const stats={order:model.n, prime:model.p, limit:K, distinctRows:rowCount,
               unions:unions.size,nontrivial:0, graphs:0,colorings:0,splits:0,depth:0};
  for (const item of table.charts) {
    const id = key(item.row);
    requireTest(unions.has(id) && !reflected.has(id),"missing or duplicate union");
    reflected.add(id);
    const palette=new Set(item.row);
    const support=options.map((_,i)=>i)
        .filter(i=>options[i].novel.every(v=>palette.has(v)));
    requireTest(equal(support,item.support),"incorrect support");
    if(support.length<=K) {
      requireTest(!item.charts.length,"unneeded graph");
      continue;
    }
    stats.nontrivial++;
    requireTest(palette.size===6 || palette.size===7,"two or more spare colors");
    const pair=support.map(i=>support.map(j=>model.squared(options[i],options[j])));
    const additions=new Set([0]);
    if(palette.size===6)
      for(let i=0;i<support.length;i++) for(let j=0;j<i;j++)
        if(!palette.has(pair[i][j]) && !model.pal.has(pair[i][j]))
          additions.add(pair[i][j]);
    requireTest(additions.size===item.charts.length,"missing edge palette");
    for (const chart of item.charts) {
      requireTest(additions.delete(chart.extra),"duplicate or foreign edge palette");
      const graph=pair.map((row,i)=>row.map((d,j)=>i!==j &&
          (model.pal.has(d)||palette.has(d)||chart.extra===d)));
      verifyProof(graph,support.map((_,i)=>i),K,chart.proof,stats);
      stats.graphs++;
    }
  }
  return stats;
}

if (process.argv[1] && import.meta.url === new URL("file:"+process.argv[1]).href) {
  for(const [n,p,missing] of [[14,20021,-1],[15,20011,0]]) {
    const filename=new URL("./axial-colors-"+n+".json",import.meta.url);
    const table=JSON.parse(readFileSync(filename,"utf8"));
    requireTest(table.n===n && table.p===p && table.limit===(n===14?4:6),
                "wrong case header");
    console.log(JSON.stringify(verifyOne(axisFinite(n,false,missing,p,7),table)));
  }
}
