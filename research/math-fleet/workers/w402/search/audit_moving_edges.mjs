import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { resolve } from "node:path";
import { auditSubset } from "./audit_subset_source.mjs";

function auditFixedCopies(source, distance) {
  const limit = 21;
  const stars = Array(limit).fill(0n), endpoints = [];
  for (let a=1; a<limit; a++) for (let b=0; b<a; b++) {
    const position = endpoints.push([a,b])-1, bit = 1n << BigInt(position);
    stars[a] |= bit; stars[b] |= bit;
  }
  const position = Array(211).fill(-1);
  for (let i=0; i<210; i++) position[Number((1n<<BigInt(i))%211n)] = i;
  const report = {distance, embeddings:0, selected_edges:0, checked_by_single_mask:0, individually_mapped:0, all_fixed:0, fixed_endpoints:0, moved_endpoints:0};
  const replay = auditSubset(source, distance, {sharedLayers:true, onEmbedding(i,child,host,labels,edges) {
    let changed=0n, mask=0n, physicalHost=0n;
    for (let v=0;v<labels.length;v++) {
      if(labels[v]!==v){changed |= stars[v];report.moved_endpoints++} else report.fixed_endpoints++;
    }
    if(changed===0n)report.all_fixed++;
    for (let v=1;v<host.length;v++) for (let u=0;u<v;u++) {
      if((host[v]>>u)&1)physicalHost |= 1n << BigInt(v*(v-1)/2+u);
    }
    for (const [u,v] of edges) mask |= 1n << BigInt(v*(v-1)/2+u);
    let moving=mask & changed;
    const stable=mask ^ moving;
    if((stable & physicalHost)!==stable)throw Error("fixed part absent in the actual host");
    let direct=0;
    while(moving){
      const next=moving & (moving-1n), index=position[Number((moving-next)%211n)];
      if((next | (1n<<BigInt(index)))!==moving)throw Error("invalid sparse restoration");
      const [a,b]=endpoints[index];
      if(labels[a]===a&&labels[b]===b)throw Error("redundant moved edge");
      if(!((host[labels[a]] >> labels[b])&1))throw Error("moved image absent in actual host");
      direct++;moving=next;
    }
    if(direct!==edges.filter(([u,v])=>labels[u]!==u||labels[v]!==v).length)throw Error("a moved edge was skipped");
    report.embeddings++;report.selected_edges+=edges.length;
    report.individually_mapped+=direct;report.checked_by_single_mask+=edges.length-direct;
  }});
  if(report.embeddings!==replay.witnesses.embedding || report.selected_edges!==report.checked_by_single_mask+report.individually_mapped)throw Error("copy accounting");
  return report;
}

const [workerDir] = process.argv.slice(2);
if (!workerDir) throw Error("supply the W402 worker directory");
const read = path => readFileSync(resolve(workerDir,path),"utf8");
const receipts = JSON.parse(read("checker/moving-edge-copies.json"));
const original = JSON.parse(read("checker/subset-packet.json"));
for (const expected of receipts.cases) {
  const distance=expected.distance;
  const input=original.cases.find(x=>x.role===(distance<=5?"distance "+distance:"distance six or greater"));
  const source=read(input.source);
  if (createHash("sha256").update(source).digest("hex")!==input.sha256) throw Error("different original certificate");
  const actual=auditFixedCopies(source,distance);
  if (JSON.stringify(actual)!==JSON.stringify(expected)) throw Error("different embedding replay");
  console.log(JSON.stringify(actual));
}
