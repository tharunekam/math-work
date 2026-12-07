/** Refine a right-footprint predicate with every mixed progression in the first 67 physical sites. */
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {rightAvail} from "./exact-right.mjs";

function population(w) {
  let n=0;
  while (w) { w&=w-1; n++; }
  return n;
}

/** The terminals of the diagram are numbered 0 and 1; later nodes are [site,no,yes]. */
export function nearConflictCover(words,availability,bdd) {
  const rules=[];
  for(let d=1;3*d<67;d++)for(let a=0;a<45&&a+3*d<67;a++){
    const sites=[a,a+d,a+2*d,a+3*d];
    const front=sites.filter(i=>i<45),right=sites.filter(i=>i>=45);
    if(right.length!==2&&right.length!==3)continue;
    let lo=0,hi=0,near=0;
    for(const i of front){if(i<32)lo|=1<<i;else hi|=1<<(i-32);}
    for(const i of right)near|=1<<(i-45);
    rules.push({lo,hi,near,origin:[a,d],slots:right.map(i=>i-45)});
  }
  const truth=new Int8Array(1<<22);
  function bddTrue(mask) {
    if(truth[mask])return truth[mask]===1;
    let id=bdd.length+1;
    while(id>=2){const [site,no,yes]=bdd[id-2];id=mask&(1<<site)?yes:no;}
    truth[mask]=id?1:-1;
    return id===1;
  }
  let positive=0,negative=0,bddOnly=0,queries=0,branches=0,dead=0,good=0,maximum=0;
  const histogram=new Map();
  for(let i=0;i<words.length;i++){
    const mask=availability[i]&((1<<22)-1);
    if(!bddTrue(mask)){bddOnly++;negative++;continue;}
    const leftLow=words[i]>>>0,leftHigh=Math.floor(words[i]/2**32);
    const edges=rules.filter(r=>(leftLow&r.lo)===r.lo&&(leftHigh&r.hi)===r.hi&&(mask&r.near)===r.near);
    edges.sort((a,b)=>population(a.near)-population(b.near)||a.near-b.near);
    const seen=new Map();
    let visited=0;
    function search(allowed){
      if(seen.has(allowed))return seen.get(allowed);
      visited++;queries++;
      if(!bddTrue(allowed)){dead++;seen.set(allowed,false);return false;}
      const rule=edges.find(r=>(r.near&allowed)===r.near);
      if(!rule){good++;seen.set(allowed,true);return true;}
      branches++;
      let pts=rule.near;
      while(pts){const bit=pts&-pts;pts^=bit;if(search(allowed^bit)){seen.set(allowed,true);return true;}}
      seen.set(allowed,false);
      return false;
    }
    if(search(mask))positive++;else negative++;
    maximum=Math.max(maximum,visited);
    histogram.set(visited,(histogram.get(visited)??0)+1);
  }
  return {physical_words:words.length,excluded:negative,feasible_near:positive,excluded_by_bdd_alone:bddOnly,
    additional_near:negative-bddOnly,physical_crossing_rows:rules.length,searched_inputs:words.length-bddOnly,
    visited_after_bdd_filter:queries,omission_forks:branches,dead_leaves:dead,feasible_leaves:good,
    max_visited_per_input:maximum,visit_histogram:[...histogram.entries()].sort((a,b)=>a[0]-b[0])};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const get=p=>readFileSync(new URL(p,import.meta.url));
  const meta=JSON.parse(get("./right19-world.json")),bytes=get("./right19.bdd"),nodes=[];
  if(createHash("sha256").update(bytes).digest("hex")!==meta.sha256)throw Error("Diagram hash mismatch");
  let cursor=0;
  function integer(){
    let value=0,shift=0;
    for(;;){if(cursor>=bytes.length||shift>28)throw Error("Invalid diagram");
      const b=bytes[cursor++];value+=(b%128)*2**shift;if(b<128)return value;shift+=7;}
  }
  for(const [site,n] of meta.bdd_layers.entries())for(let j=0;j<n;j++)nodes.push([site,integer(),integer()]);
  if(cursor!==bytes.length||nodes.length!==meta.bdd_nodes)throw Error("Incorrect diagram length");
  const data=get("../../../census/population22.u64le");
  if(createHash("sha256").update(data).digest("hex")!=="cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0")throw Error("Catalogue hash mismatch");
  const words=[],av=[];
  for(let i=0;i<data.length;i+=8){const w=data.readBigUInt64LE(i);words.push(Number(w));av.push(Number(rightAvail(w)&((1n<<22n)-1n)));}
  console.log(JSON.stringify(nearConflictCover(words,av,nodes),null,2));
}
