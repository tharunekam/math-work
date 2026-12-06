/** Independently compare graph proof text and verify the registered decomposition from its root. */
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {join} from "node:path";

function auditRelocation(distance, originals, shared, digest) {
  const old=new Map(originals.map(f=>[f.path,f])), actual=new Map(shared.map(f=>[f.path,f.source]));
  if(old.size!==actual.size||[...old].some(([name])=>!actual.has(name)))throw Error("different public paths");
  const undo=s=>distance<5?s:s.replaceAll("Erdos64ShellSearch"+distance,"W402Shell").replaceAll("Erdos64ShellCycles"+distance,"Erdos64ShellCycles");
  const root=originals[0], movedNS="Erdos64MarkedTables.Distance"+distance;
  const rootSrc=undo(actual.get(root.path)), bankStart=rootSrc.indexOf("namespace "+movedNS+"\n\n"), bankEnd=rootSrc.indexOf("end "+movedNS+"\n\n",bankStart);
  if(bankStart<0||bankEnd<0)throw Error("missing shared natural-number block");
  const content=rootSrc.slice(bankStart+("namespace "+movedNS+"\n\n").length,bankEnd), entries=new Map();
  for(const group of content.split("\n\n")){
    if(!group)continue;
    const m=group.match(/^def ([A-Za-z0-9_]+Data) : ℕ := (0x[0-9a-f]+)$/);
    if(!m||entries.has(m[1]))throw Error("the common bank contains a nonliteral or duplicate declaration");
    entries.set(m[1],m[2]);
  }
  const beginning=rootSrc.slice(0,bankStart),end=rootSrc.slice(bankEnd+("end "+movedNS+"\n\n").length);
  const publicKernel=distance<5?"":(()=>{
    const s=originals.find(f=>f.kind==="proof").source, i=s.indexOf("\n")+1, j=s.indexOf("namespace Erdos64ShellCycles.ShellDistance"+distance+"Region");
    if(j<=i)throw Error("missing original shell helper boundary");return s.slice(i,j);
  })();
  const oldFirst=root.source.indexOf("\n")+1;
  const originalRootWithKernel=root.source.slice(0,oldFirst)+publicKernel+root.source.slice(oldFirst);
  if(beginning+end!==originalRootWithKernel)throw Error("the public reduction's mathematical text changed");
  const reports=[];
  for(const f of originals){
    const newer=undo(actual.get(f.path));
    if(f.path===root.path){reports.push({path:f.path,kind:"root",original:digest(f.source),relocated:digest(actual.get(f.path)),mathematicalBody:digest(originalRootWithKernel)});continue;}
    if(f.kind==="reduction"){
      if(newer!==f.source)throw Error("a nested case distinction changed");
      reports.push({path:f.path,kind:f.kind,original:digest(f.source),relocated:digest(actual.get(f.path)),mathematicalBody:digest(f.source)});continue;
    }
    let oldBody=f.source;
    if(publicKernel){
      const at=oldBody.indexOf("\n")+1;
      if(!oldBody.slice(at).startsWith(publicKernel))throw Error("a previously shared graph lemma differs");
      oldBody=oldBody.slice(0,at)+"\n"+oldBody.slice(at+publicKernel.length);
    }
    for(const [name,value] of entries){
      const literal="private def "+name+" : ℕ := "+value+"\n\n";
      const at=oldBody.indexOf(literal);
      if(at<0||oldBody.indexOf(literal,at+1)!==-1)throw Error("the original does not have the exact unique old numeral");
      oldBody=oldBody.slice(0,at)+oldBody.slice(at+literal.length);
    }
    const opening="open "+movedNS+"\n", at=newer.indexOf(opening);
    if(at<0||newer.indexOf(opening,at+1)!==-1)throw Error("unexpected shared namespace scope");
    if(newer.slice(0,at)+newer.slice(at+opening.length)!==oldBody)throw Error("the actual graph induction, certificate check, or theorem text changed");
    reports.push({path:f.path,kind:f.kind,original:digest(f.source),relocated:digest(actual.get(f.path)),mathematicalBody:digest(oldBody)});
  }
  return {distance,sharedTables:entries.size,sourceComparisons:reports};
}

function checkGraphHierarchy(rootTarget, files) {
  const sources=new Map(files.map(f=>[f.path,f.source])), used=new Set(), bins={}, leaves=[];
  if(sources.size!==files.length)throw Error("duplicate public source");
  function visit(target){
    const proof="proofs/"+target+".lean", reduction="reductions/"+target+".R1.lean";
    if(sources.has(proof)===sources.has(reduction))throw Error("missing or multiply discharged public target "+target);
    if(sources.has(proof)){
      const bits=target.split("."),id=bits.pop(), wanted="theorem OMA.solution : OMA.R_"+bits.join("_")+"."+id+" := by";
      if(!sources.get(proof).includes(wanted))throw Error("unmatched registered proof "+proof);
      used.add(proof);leaves.push(proof);return;
    }
    if(used.has(reduction))throw Error("cycle in registered reductions");
    const s=sources.get(reduction), ids=[...s.matchAll(/^def H([1-4]) : Prop :=/gm)].map(m=>Number(m[1]));
    if(ids.length<2||ids.length>4||ids.some((v,i)=>v!==i+1))throw Error("malformed case list "+reduction);
    const names=target.split("."),last=names.pop(), expected="theorem main : "+ids.map(i=>"H"+i).concat("OMA.R_"+names.join("_")+"."+last).join(" → ")+" := by";
    if(!s.includes(expected))throw Error("main has a different registered target in "+reduction);
    bins[ids.length]=(bins[ids.length]||0)+1;used.add(reduction);
    for(const i of ids)visit(target+".R1.H"+i);
  }
  visit(rootTarget);
  if(used.size!==sources.size)throw Error("extra unreachable submission source");
  return {rootTarget,files:files.length,reductionsByArity:bins,proofs:leaves.length,paths:[...used]};
}

const [worker, distinct, shared] = process.argv.slice(2);
if(!worker||!distinct||!shared)throw Error("usage: audit_graph_partition.mjs WORKER ORIGINAL_GEOMETRIC_DIRECTORY SHARED_DIRECTORY");
const read = (base, name) => readFileSync(join(base,name),"utf8");
const digest = s => createHash("sha256").update(s,"utf8").digest("hex");
const meta = ["near","shell"].flatMap(n=>JSON.parse(read(worker,"checker/"+n+"-geometric-files.json")).files);
const final = JSON.parse(read(worker,"checker/shared-geometric-files.json")).files;
const rows = JSON.parse(read(worker,"publication/all-distances.json")).rows;
const checks=[];
const readSource=(base, row)=>{
  const source=read(base,row.path);
  if(digest(source)!==row.sha256)throw Error("source digest differs for "+row.path);
  return {...row,source};
};
const sharedFiles=final.map(f=>readSource(shared,f));
for(const d of [2,3,4,5,6]) {
  checks.push(auditRelocation(d,meta.filter(r=>r.distance===d).map(r=>readSource(distinct,r)),
    sharedFiles.filter(r=>r.distance===d),digest));
}
const accepted=[0,1,2,8,9,10].map(i=>{
  const r=rows[i], source=read(worker,r.source);
  if(digest(source)!==r.sha256)throw Error("original accepted source digest differs");
  return {path:r.path,source};
});
const hierarchy=checkGraphHierarchy(JSON.parse(read(worker,"STATE.json")).problem_id,[...accepted,...sharedFiles]);
const expected=JSON.parse(read(worker,"checker/shared-graph-proof-audit.json"));
if(JSON.stringify(checks)!==JSON.stringify(expected.partitions)||JSON.stringify(hierarchy)!==JSON.stringify(expected.hierarchy))
  throw Error("the independent whole-tree and source receipts disagree");
console.log(JSON.stringify({files:hierarchy.files,terminalProofs:hierarchy.proofs,
  reductions:hierarchy.reductionsByArity,identicalMathematicalBodies:checks.reduce((n,r)=>n+r.sourceComparisons.length,0)}));
