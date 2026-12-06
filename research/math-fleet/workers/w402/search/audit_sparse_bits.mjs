import { readFileSync } from "node:fs";
import { join } from "node:path";
import { gunzipSync } from "node:zlib";

const dir=process.argv[2], source=readFileSync(join(dir,"sparse-bits","SparseBits.lean"),"utf8");
const bank=BigInt(source.match(/private def positions : Nat := (0x[0-9a-f]+)/)[1]);
const at=bit=>Number((bank >> (8n*(bit%211n))) & 255n);
const meta=JSON.parse(readFileSync(join(dir,"checker","sparse-bits.json"),"utf8"));
const residues=new Set();
for(let i=0;i<210;i++) {
  const one=1n << BigInt(i);
  if(residues.has(one%211n) || at(one)!==i)throw Error("single-bit position differs");
  residues.add(one%211n);
}
let actual={order_of_two_mod_211:residues.size,graph_rows:0,selected_edges_checked:0,baseline_log_halvings:0,sample_graphs:0,sample_edges:0};
const sample=new Map(meta.sample.map(x=>[x.distance+"/"+x.row,x]));
for(let d=2;d<=9;d++) {
  const data=JSON.parse(gunzipSync(readFileSync(join(dir,"search","certificates","near-distance"+d+".json.gz"))));
  for(const [r,[n,edges]] of data.rows.entries()) {
    const indices=new Set(edges.map(([u,v])=>Math.max(u,v)*(Math.max(u,v)-1)/2+Math.min(u,v)));
    let mask=0n;
    for(const i of indices) {mask |= 1n << BigInt(i);actual.baseline_log_halvings+=i;}
    const item=sample.get(d+"/"+r);
    if(item) {
      if(item.order!==n || item.edges!==indices.size || BigInt(item.mask)!==mask)throw Error("sample provenance differs");
      actual.sample_graphs++;actual.sample_edges+=indices.size;
    }
    while(mask) {
      const rest=mask & (mask-1n),i=at(mask-rest);
      if(!indices.delete(i) || (rest | (1n << BigInt(i)))!==mask)throw Error("sparse selection differs");
      actual.selected_edges_checked++;mask=rest;
    }
    if(indices.size)throw Error("omitted selected edge");
    actual.graph_rows++;
  }
}
if(Object.keys(actual).some(k=>actual[k]!==meta.numerical[k]))throw Error("coverage differs");
console.log(JSON.stringify(actual));
