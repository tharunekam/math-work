"use strict";
function assignAxes(root,rows){
 const m=BigInt(root.m),sq=m*m,limit=2n*m,f=[0n,1n];while(f.at(-1)<=m*m)f.push(f.at(-1)+f.at(-2));
 const axes=new Map(),groups=new Map(),choices=new Map();let pairCount=0;
 for(const row of rows){if(!row.hit)continue;const {idx,coordinate,hit}=row,ord=coordinate==="ordinary",to=hit.alternative;
   const d=ord?f[to]-f[idx]:f[to]*f[to]-f[idx]*f[idx],p=BigInt(hit.p);
   if(d!==BigInt(hit.D)||p!==sq-d||p===sq||p<3n||p%2n===0n||((f[idx]^f[to])&1n))throw Error("axis verification");
   axes.set((ord?"i":"j")+idx,row);
 }
 for(let j=2;f[j]*f[j]+1n<=limit;j++){const z=f[j]*f[j],jr=axes.get("j"+j);
 for(let i=2;i<f.length;i++){const u=f[i]+z;if(u>limit)break;if(!((f[i]|f[j])&1n))continue;pairCount++;
  const ir=axes.get("i"+i),w=jr||ir,old=choices.get(u),rank=jr?2:ir?1:0;if(old&&old.rank>=rank)continue;
  if(w){const s=jr?i:w.hit.alternative,t=jr?w.hit.alternative:j;if(BigInt(w.hit.p)+f[s]+f[t]*f[t]!==sq+u||!((f[s]|f[t])&1n))throw Error("alternative");}
  choices.set(u,{i,j,rank,axis:w||null});
 }}
 const free=[];for(const [u,v] of choices){if(!v.axis){free.push({u:String(u),i:v.i,j:v.j});continue;}
  const key=v.axis.hit.p;if(!groups.has(key))groups.set(key,{p:key,count:0,rows:new Set()});let g=groups.get(key);g.count++;g.rows.add(v.axis.coordinate+"-"+v.axis.idx);}
 return {root,eligible_pairs:pairCount,distinct_inputs:choices.size,covered_by_axis_candidates:choices.size-free.length,uncovered_after_axes:free.length,candidate_groups:[...groups.values()].map(g=>({...g,rows:[...g.rows]})),free};
}
if(typeof module!=="undefined")module.exports={assignAxes};
