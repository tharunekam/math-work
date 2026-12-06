"use strict";
const {visit}=require("./exact-energy-path");
function listCandidates(order,L,weights,thresholds,limit=100000) {
 const n=order-1,marks=[Infinity,0,1,2,4,8,16,32,64,128],num=marks.length;
 const scores=Array.from({length:n+1},(_,i)=>Array.from({length:n+1},(_,j)=>{
  if(!i||!j||(i-j)**2+Math.abs(i-j)>L)return null;
  const [R,B]=weights(i,j).map(Number),v=marks.map(t=>t===Infinity?R:(B+t*R));
  if(v.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>Number.MAX_SAFE_INTEGER/n))throw Error("unsafe edge score");
  return v;
 }));
 const layers=[],stats=visit(order,L,(i,keys,next,edges)=>{
  const first=new Uint32Array(keys.length+1);for(let p=0;p<edges.length;p+=3)first[edges[p]+1]+=3;
  for(let z=0;z<keys.length;z++)first[z+1]+=first[z];
  layers.push({i,edges,first,a:keys.length,b:next.length});
 });
 let suffix=new Float64Array(num);
 for(let h=layers.length-1;h>=0;h--){
  const layer=layers[h],{i,edges}=layer;layer.after=suffix;
  const before=new Float64Array(layer.a*num);before.fill(-Infinity);
  for(let e=0;e<edges.length;e+=3){
   const from=edges[e]*num,to=edges[e+1]*num,v=scores[i][edges[e+2]];
   for(let k=0;k<num;k++)before[from+k]=Math.max(before[from+k],suffix[to+k]+v[k]);
  }
  suffix=before;
 }
 const bounds=thresholds.map(([R,G])=>marks.map(t=>(t===Infinity?R:-G+t*R)*L));
 const rows=[],perm=Array(order).fill(0),total=new Float64Array(num);let nodes=0,leaves=0;
 function walk(h,id,ok){
  if(!ok.length||leaves>limit)return;
  if(h===n){leaves++;if(leaves<=limit)rows.push(perm.map((v,j)=>v===j?null:[j,v]).filter(Boolean));return;}
  nodes++;
  const q=layers[h],i=q.i;for(let e=q.first[id];e<q.first[id+1];e+=3){
   const d=q.edges[e+2],dest=q.edges[e+1],offset=dest*num,sc=scores[i][d],survive=[];
   for(const z of ok){const target=bounds[z];let yes=true;
    for(let k=0;k<num;k++){if(total[k]+sc[k]+q.after[offset+k]<target[k]){yes=false;break;}}
    if(yes)survive.push(z);
   }
   if(survive.length){for(let k=0;k<num;k++)total[k]+=sc[k];perm[i]=d;walk(h+1,dest,survive);for(let k=0;k<num;k++)total[k]-=sc[k];}
  }
 }
 walk(0,0,thresholds.map((v,i)=>i));return {stats,nodes,leaves,limited:leaves>limit,rows};
}
module.exports={listCandidates};
