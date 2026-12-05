import { readFileSync,writeFileSync } from "node:fs";
import { join } from "node:path";
import { makeCandidates } from "./independent_field_candidates.mjs";

function latticeTable(points) {
 const values=[], pattern=[];
 for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++){
   const dx=points[i][0]-points[j][0],dy=points[i][1]-points[j][1];
   const q=dx*dx+dx*dy+dy*dy;
   if(!values.includes(q))values.push(q);
   pattern.push(values.indexOf(q));
 }
 return [pattern,{f:null,lengths:values.map(String)}];
}

function extendFourteen(pattern, solution) {
 const {candidates,old,d2,baseEdges}=makeCandidates(pattern,solution,14,false,8);
 const counts=new Map();
 for(const d of baseEdges)counts.set(d,1+(counts.get(d)||0));
 const profiles={}; let maxAdded=0;
 const delta=(freq,value)=>freq.set(value,1+(freq.get(value)||0));
 function visit(start,ids,freq) {
   const n=14+ids.length, label=n+":"+freq.size;
   const histogram=[...freq.values()].sort((a,b)=>a-b);
   if (histogram.reduce((a,b)=>a+b,0)!==n*(n-1)/2)throw Error("incorrect edge budget");
   const v=(profiles[label]||={});const key=histogram.join(",");
   (v[key]||={copies:0,example:ids}).copies++;
   maxAdded=Math.max(maxAdded,ids.length);
   for(let i=start;i<candidates.length;i++){
      const next=new Map(freq);
      for(const val of candidates[i].row)delta(next,val);
      if(next.size>8)continue;
      for(const j of ids)delta(next,d2(candidates[j].p,candidates[i].p));
      if(next.size<=8)visit(i+1,[...ids,i],next);
   }
 }
 visit(0,[],counts);
 return {candidates:candidates.length,max_added:maxAdded,profiles};
}

function polygonTable(n,dropFirst,withCenter) {
  const polys={13:[-1,3,6,-4,-5,1,1],14:[1,-2,-1,1],15:[1,4,-4,-1,1]};
  const modulus=polys[n],degree=modulus.length-1;
  let prev=Array(degree).fill(0),cur=Array(degree).fill(0);
  prev[0]=2;cur[1]=1;
  const chord={};
  for(let h=1;h<=Math.floor(n/2);h++){
    const v=cur.map(x=>-x);v[0]+=2;chord[h]=v;
    const next=[0,...cur];
    for(let t=0;t<degree;t++)next[t]-=next[degree]*modulus[t]+prev[t];
    prev=cur;cur=next.slice(0,degree);
  }
  const vertices=Array.from({length:n},(_,i)=>i).slice(dropFirst?1:0);
  if(withCenter)vertices.push(-1);
  const one=Array(degree).fill(0);one[0]=1;
  const palette=[],pattern=[];
  for(let i=0;i<vertices.length;i++)for(let j=i+1;j<vertices.length;j++){
    const a=vertices[i],b=vertices[j],delta=Math.abs(a-b);
    const coeffs=(a===-1||b===-1)?one:chord[Math.min(delta,n-delta)];
    const id=coeffs.join(",");
    if(!palette.includes(id))palette.push(id);
    pattern.push(palette.indexOf(id));
  }
  return [pattern,{f:modulus.map(String),lengths:palette.map(v=>v.split(","))}];
}

const [root,destination]=process.argv.slice(2);
const read = p => JSON.parse(readFileSync(join(root,p),"utf8"));
const baseline=read("eight-distances/partA.json");
const lattice=read("seven-distances/fourteen/result.json").sets;
const rows=lattice.map(model=>extendFourteen(...latticeTable(model.points.map(pair=>pair.map(Number)))));
for (const args of [[14,false,false],[15,true,false],[13,false,true]])
  rows.push(extendFourteen(...polygonTable(...args)));
const result={source:"2291ca086a40cbe91af37edcaaa608d5d0b4cab1",core_count:84,records:[],spectra:{}};
for (const [index,row] of rows.entries()) {
  const recorded=baseline[index];
  if(row.max_added!==recorded.max_added||row.candidates!==recorded.candidates)
    throw Error("Independent source's candidate list or maximum disagrees at "+index);
  result.records.push({model:recorded.set,candidates:row.candidates,maximum_added:row.max_added});
  for(const [group,all] of Object.entries(row.profiles)){
    const totals=result.spectra[group]??={extensions:0,profiles:{}};
    for(const [counts,entry] of Object.entries(all)){
      const item=totals.profiles[counts]??={count:0,source:[recorded.set,entry.example]};
      item.count+=entry.copies;
      totals.extensions+=entry.copies;
    }
  }
}
for(const [key,group] of Object.entries(result.spectra)){
  const sites=Number(key.split(":")[0]);
  group.minimum_rare=Math.min(...Object.keys(group.profiles).map(p=>p.split(",").map(Number).filter(c=>c<=sites).length));
  console.log(key,group.extensions,Object.keys(group.profiles).length,group.minimum_rare);
}
writeFileSync(destination,JSON.stringify(result,null,2)+"\n");
