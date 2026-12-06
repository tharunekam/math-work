import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { auditSubset } from "./audit_subset_source.mjs";
import { findDeletion } from "./audit_vertex_deletions.mjs";
import { forcedClosure } from "./audit_capacity_trails.mjs";

function bitCard(bits) {
  let count = 0;
  for (let v=bits; v; v&=v-1) count++;
  return count;
}

function smallSplit(host,span,depth,width) {
  const cut=findDeletion(host,5);
  if(cut)return {...cut,steps:[]};
  const proof=forcedClosure(host,span,210,true);
  if(!proof||proof.kind!=="undecided")return proof;
  if(!depth)return null;
  const {x,mask}=proof.split;
  if(bitCard(mask)>width)return null;
  const branches=[];
  for(let m=mask;m;m&=m-1) {
    const y=31-Math.clz32(m&-m), g=proof.host.slice();
    g[x]|=1<<y;g[y]|=1<<x;
    const result=smallSplit(g,span,depth-1,width);
    if(!result)return null;
    branches.push([y,result]);
  }
  return {kind:"split",steps:proof.steps,x,branches};
}

export function measureSplit(src,d,depth,width) {
  const edges=[],branches=[],caps=[],examples=[], trace=[];
  let j=-1;
  const res=auditSubset(src,d,{sharedLayers:true,onExtension(i,h,ix){j=ix;branches[i]=(branches[i]??0)+1},
  onReference(i,c,n,h){ if(findDeletion(h,5))return;const cut=smallSplit(h,15,depth,width);if(cut){(trace[i]??=[]).push([cut.kind,cut.steps.length]);caps[i]=(caps[i]??0)+1;
      if(examples.length<3)examples.push({i,j,c,...cut,host:h});return} (edges[i]??=[]).push(c)}});
  const used=new Set([res.root]);for(let i=res.root;i>=0;i--)if(used.has(i))for(const c of edges[i]??[])used.add(c);
  const kinds={},depths={};for(const i of used)for(const [kind,num]of trace[i]??[]){kinds[kind]=(kinds[kind]??0)+1;depths[num]=(depths[num]??0)+1;}return {d,kinds,depths,rows:used.size,extensions:[...used].reduce((n,i)=>n+branches[i],0),
    extraCuts:[...used].reduce((n,i)=>n+(caps[i]??0),0),examples};
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [, , file, dText, depthText, widthText]=process.argv;
  const d=Number(dText), depth=Number(depthText), width=Number(widthText);
  if(!Number.isInteger(d)||d<2||d>9||!Number.isInteger(depth)||depth<0||!Number.isInteger(width)||width<1)
    throw Error("expected original Lean source, distance, split depth and maximum width");
  const result=measureSplit(readFileSync(file,"utf8"),d,depth,width);
  console.log(JSON.stringify(result));
}
