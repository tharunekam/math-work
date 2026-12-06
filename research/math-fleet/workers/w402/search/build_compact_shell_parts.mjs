/** Emit the optional marked-diagram proof partition for the original distance-five and distance-six cases. */
import {createHash} from "node:crypto";
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {dirname,join} from "node:path";
import {newLeaf} from "./marked_packet.mjs";
import {caseReduction,proveActiveIntervals,graphTarget} from "./marked_budget_packet.mjs";

function build(distance,source,path,plan,kernel,bridge,api,hash) {
  if(plan.distance!==distance||![5,6].includes(distance))throw Error("unsupported marked-shell case");
  const patterns=new Map(plan.patterns.map(p=>[p.id,p])),files=[];
  function output(path,source,extra) {
    const bytes=new TextEncoder().encode(source).length;
    if(bytes>512*1024||/\b(?:sorry|admit|native_decide)\b/.test(source)||files.some(f=>f.path===path))
      throw Error("invalid generated graph submission "+path);
    files.push({path,bytes,sha256:hash(source),...extra,source});
  }
  function visit(node,target,current,excluded) {
    if(Object.hasOwn(node,"leaf")) {
      const leaf=plan.cases[node.leaf],registered=api.graphTarget(target);
      if(leaf.root!==current||JSON.stringify(leaf.excluded)!==JSON.stringify(excluded))
        throw Error("incorrect conditional graph case");
      const scope={ns:registered.parent,module:registered.parent.replace("OMA.","OMAReductions.")};
      const base=api.newLeaf(source,source,scope,distance,node.leaf,{root:current,excluded_patterns:excluded},
                             plan.patterns,leaf.intervals,kernel,registered.parent+"."+registered.last,bridge);
      const text=api.proveActiveIntervals(base,leaf.intervals);
      if(!text.includes("apply shell_search_from_marked_row"))throw Error("wrong guarded search theorem");
      output(target,text,{kind:"proof",rows:leaf.rows,extensions:leaf.extensions});
      return;
    }
    const reduced=api.caseReduction(target,distance,plan.root,current,excluded,node.diagram,patterns);
    output(reduced.path,reduced.text,{kind:"reduction",diagram:node.diagram});
    visit(node.present,reduced.children[0],node.diagram,excluded);
    visit(node.absent,reduced.children[1],current,[...excluded,node.diagram]);
  }
  visit(plan.tree,path,plan.root,[]);
  return files;
}

const [worker,out]=process.argv.slice(2);
if(!worker||!out)throw Error("expected worker and output directories");
const read=p=>readFileSync(join(worker,p),"utf8");
const hash=s=>createHash("sha256").update(s).digest("hex");
const original=JSON.parse(read("publication/all-distances.json")).rows;
const plans=JSON.parse(read("checker/compact-marked-partitions.json"));
const expected=JSON.parse(read("checker/shell-geometric-files.json"));
const emitted=[];
for(const d of [5,6]){
  const row=original[d+1],raw=read(row.source);
  if(hash(raw)!==row.sha256||row.blob!==plans[d].blob)throw Error("original public file differs");
  const files=build(d,raw,row.path,plans[d],read("conditional/ConditionalRows.lean"),
    read("conditional/ShellMarkedRows.lean"),{newLeaf,caseReduction,proveActiveIntervals,graphTarget},hash);
  for(const {source,...meta} of files){
    const target=join(out,meta.path);
    mkdirSync(dirname(target),{recursive:true});
    writeFileSync(target,source,"utf8");
    emitted.push({distance:d,...meta});
  }
}
if(JSON.stringify(emitted)!==JSON.stringify(expected.files))throw Error("reconstructed proofs differ from the source manifest");
console.log(JSON.stringify({verified_sources:emitted.length,largest_bytes:Math.max(...emitted.map(f=>f.bytes)),
  largest_proof_rows:Math.max(...emitted.map(f=>f.rows||0))}));
