'use strict';
/* Input: {key,rows,root} from the original dense_prefix_forest.lean_forest.
   No kernel proof is replaced. This module is a bundle/compilation planner. */
function partition(original, options={}) {
  const {key,rows,root}=original;
  const {subtreeRows=112,bundleRows=448,pageRows=56}=options;
  if(!Number.isInteger(key)||key<0||key>=4096||![subtreeRows,bundleRows,pageRows].every(v=>Number.isSafeInteger(v)&&v>=1)||subtreeRows>bundleRows)throw Error("invalid parameters");
  const tag=String(key).padStart(4,"0"), prefix="tree"+tag+"x", mod="Fibre21SplitK"+tag;
  const re=new RegExp("\\b"+prefix+"(\\d+)\\b","g");
  const parent=Array(rows.length).fill(-1),kids=[],size=[],names=[];
  rows.forEach((line,i)=>{
    const match=[...line.matchAll(re)], name=match[0]?.[0];
    if(!name||Number(match[0][1])!==i||!line.startsWith("private theorem "+name+" : "))throw Error("row identity "+i);
    if(new Set(match.slice(1).map(m=>m[0])).size!==match.length-1||match.length>3)throw Error("unexpected tree arity "+i);
    names[i]=name;kids[i]=match.slice(1).map(m=>{
      const j=Number(m[1]); if(j>=i||j<0||name===m[0]||names[j]!==m[0]||parent[j]!==-1)throw Error("non-tree dependency "+i);
      parent[j]=i;return j;
    });
    size[i]=1+kids[i].reduce((a,j)=>a+size[j],0);
  });
  const last=rows.length-1;
  if(last<0||names[last]!==root||size[last]!==rows.length||parent.some((v,i)=>(i===last)!==(v===-1)))throw Error("uncovered roots");
  const roots=[],joins=[];
  function split(i){if(size[i]<=subtreeRows){roots.push(i);return;}kids[i].forEach(split);joins.push(i);}
  split(last);
  const parts=[];let batch=[],cost=0;
  function flush(){if(batch.length)parts.push({kind:"bundle",roots:batch,count:cost});batch=[];cost=0;}
  for(const r of roots){if(cost+size[r]>bundleRows)flush();batch.push(r);cost+=size[r];}flush();
  const owner=Array(rows.length).fill(null),pages=[],keyOf=i=>String(i).padStart(4,"0");
  function emit(part,ids,label){
    part.pages=[];part.ids=ids;const own=new Set();
    for(let i=0;i<ids.length;i+=pageRows){
      const index=pages.length, page=mod+label+"P"+keyOf(part.pages.length), slice=ids.slice(i,i+pageRows),imports=new Set(["Fibre21Scores"]);
      for(const id of slice){
        if(owner[id]!==null)throw Error("repeated proof row "+id);
        for(const j of kids[id]){
          if(!owner[j])throw Error("forward dependency "+id);
          if(owner[j]!==page)imports.add(owner[j]);
          if(part.kind==="bundle"&&owner[j]!==page&&!own.has(owner[j]))throw Error("bundle dependence");
        }
        owner[id]=page;
      }
      pages.push({name:page,imports:[...imports],ids:slice});part.pages.push(index);own.add(page);
    }
  }
  parts.forEach((part,i)=>{const ids=[];function below(r){kids[r].forEach(below);ids.push(r);}
    part.roots.forEach(below);ids.sort((a,b)=>a-b);emit(part,ids,"B"+keyOf(i));});
  const join={kind:"join",roots:[last],count:joins.length};emit(join,joins,"Join");
  if(owner.some(x=>!x))throw Error("missing row");
  // To rebuild the original singleton statement, import rootModule and use root unchanged.
  return {key,root,rootModule:owner[last],subtreeRows,bundleRows,pageRows,parts,join,pages};
}
function materialize(original,plan) {
  const common=["","namespace Erdos142Interval90.Fibre21.Checked",
    "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
    "open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.DensePopulation",
    "open Erdos142Interval90.Fibre21","set_option maxRecDepth 131072","set_option maxHeartbeats 0",""];
  return Object.fromEntries(plan.pages.map(p=>[p.name+".lean",
    [...p.imports.map(m=>"import "+m),...common,...p.ids.map(i=>original.rows[i].slice("private ".length)),
       "end Erdos142Interval90.Fibre21.Checked",""].join("\n")]));
}
if(typeof module!=="undefined"){
  module.exports={partition,materialize};
  if(require.main===module){
    const fs=require("node:fs"), path=require("node:path");
    const [input,out]=process.argv.slice(2);
    if(!input||!out)throw Error("usage: node plan-original-rows.cjs original-rows.json new-directory");
    const data=JSON.parse(fs.readFileSync(input,"utf8")),p=partition(data);
    fs.mkdirSync(out,{recursive:false});
    for(const [f,src] of Object.entries(materialize(data,p)))fs.writeFileSync(path.join(out,f),src);
    fs.writeFileSync(path.join(out,"tree-plan.json"),JSON.stringify(p)+"\n");
  }
}
