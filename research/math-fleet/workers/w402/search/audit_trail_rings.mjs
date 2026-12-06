import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { resolve } from "node:path";
import { auditSubset } from "./audit_subset_source.mjs";

function auditSinglePassRings(source,distance) {
  const counts={distance,rings:0,vertices:0,pairwise_comparisons:0,edge_visits:0,invalid_examples_rejected:0};
  function accepts(graph,first,last,walk,omittedLeft=-1,omittedRight=-1) {
    const n=graph.length, adjacent=(x,y) => !((x===omittedLeft&&y===omittedRight)||(x===omittedRight&&y===omittedLeft)) && ((graph[x]>>y)&1)===1;
    if(![4,8,16].includes(walk.length)||walk[0]!==first||first>=n||!adjacent(last,first))return false;
    let seen=1<<first, previous=first;
    for(let i=1;i<walk.length;i++){
      const x=walk[i];
      if(x<0||x>=n||((seen>>x)&1)||!adjacent(previous,x))return false;
      seen|=1<<x;previous=x;
    }
    return previous===last;
  }
  const replay=auditSubset(source,distance,{sharedLayers:true,onRing(row,graph,first,last,walk){
    if(!accepts(graph,first,last,walk))throw Error("correct original ring was rejected");
    const repeated=[...walk], outside=[...walk];
    repeated[1]=first;outside[1]=graph.length;
    const mutations=[accepts(graph,first,last,repeated),accepts(graph,first,last,outside),
      accepts(graph,last,first,walk),accepts(graph,first,last,walk,walk[1],walk[2]),
      accepts(graph,first,last,walk,first,last)];
    if(mutations.some(Boolean))throw Error("malformed ring was admitted");
    counts.rings++;counts.vertices+=walk.length;counts.edge_visits+=walk.length;
    counts.pairwise_comparisons+=walk.length*(walk.length-1)/2;
    counts.invalid_examples_rejected+=mutations.length;
  }});
  if(counts.rings!==[4,8,16].reduce((sum,n)=>sum+(replay.witnesses["cycle_"+n]??0),0))throw Error("missing original cycle");
  return counts;
}

const [workerDir] = process.argv.slice(2);
if (!workerDir) throw Error("supply the W402 worker directory");
const read = path => readFileSync(resolve(workerDir,path),"utf8");
const receipts = JSON.parse(read("checker/trail-rings.json"));
const original = JSON.parse(read("checker/subset-packet.json"));
for (const expected of receipts.cases) {
  const distance=expected.distance;
  const input=original.cases.find(x=>x.role===(distance<=5?"distance "+distance:"distance six or greater"));
  const source=read(input.source);
  if (createHash("sha256").update(source).digest("hex")!==input.sha256) throw Error("different original certificate");
  const actual=auditSinglePassRings(source,distance);
  if (JSON.stringify(actual)!==JSON.stringify(expected)) throw Error("different original cycle replay");
  console.log(JSON.stringify(actual));
}
