import { restrict, optimizer, implied } from "./optimize-weighted-groups.mjs";
function refined(A,fixed,opt={}){
 const fallback=(opt.fallback??[11,13,17,19,23]).filter(q=>A.M.has(String(q))&&!Object.hasOwn(fixed,q));const branches=[];let nodes=0;
 function visit(f,d){nodes++;
  const P=restrict(A,f),trials=[{rounds:28,tau:.010,eta:.45,groupLimit:12000},{rounds:65,tau:.004,eta:.20,groupLimit:30000}];let B=null,chosen=null;
  for(const t of trials){const next=optimizer(P,{...t,noavg:true});if(!B||next.ratio<B.ratio){B=next;chosen=t;}if(B.capacity<B.total||B.ratio>1.10)break;}
  if(B.capacity<B.total){let hash=2166136261,maxWeight=0;for(let h of B.H){hash=Math.imul(hash^h,16777619)>>>0;maxWeight=Math.max(maxWeight,h);}
   branches.push({fixed:f,N:P.N,free:P.w,columns:P.C.length,search:chosen,t:B.t,hash,maxWeight,capacity:B.capacity,total:B.total,minSurvivors:Math.ceil((B.total-B.capacity)/maxWeight)});return;}
  if(d===fallback.length)throw Error("unclosed "+JSON.stringify(f)+": "+B.ratio);
  for(let ch of implied(A,fallback[d],f))visit(ch,d+1);}
 visit(fixed,0);return{ok:true,nodes,dead:0,leaves:branches};
}
export { refined };
