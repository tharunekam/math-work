import {phaseGraph} from '../exact-stars.mjs';
export function terminalInside(){
 const G=phaseGraph(30),r=[0,2,4],md=j=>(j%30+30)%30;
 return [[-2,-2,2],[-2,2,2]].map((K,idx)=>{
 const S=[G.z,...r.map(v=>G.w[v]),...r.map((v,i)=>G.minus(G.w[v],G.w[md(v+K[i])]))],W=G.minus(S[5],S[idx?3:1]),refs=[4,2,1,1,0,0,0],E=G.edges(S),next=[];
 if(!G.valid(S)||G.invariant(W)||G.get(W).norm!==151)throw Error('known tilt not verified');
 if(E.reduce((n,t)=>n+t.length,0)!==12)throw Error('tree size');
 for(let i=0;i<S.length;i++){
  const t=G.minus(S[refs[i]],S[i]),test=G.get(t);
  if(!test.norm||test.ray||test.long)throw Error('reference length must be strictly between zero and one');
  let good=[];for(let j=0;j<30;j++){const y=G.plus(S[i],G.w[j]);if(S.some(x=>G.key(x)===G.key(y)))continue;
  const T=[...S,y],e=G.edges(T);if(G.valid(T)&&!e.some((r,k)=>r.some(u=>e[u].some(w=>w!==k&&r.includes(w)))))good.push(j);}
  next.push(good);}
 return {K,edges:E,nonpureNorm:G.get(W).norm,shortReferences:refs,next};});
}