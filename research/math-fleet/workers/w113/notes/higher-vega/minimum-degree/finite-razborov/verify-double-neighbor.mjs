import { readFileSync } from 'node:fs';
import {det,characterize} from './verify-hard-boundary-models.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
function analyze(G,p) {
 const H=[417,834,676,360,720],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sum=a=>a.reduce((s,v)=>s+v,0),check=(b,k)=>{if(!b)throw Error(k);},gcd=(a,b)=>b?gcd(b,a%b):a;
 const legal=Array.from({length:2048},(_,i)=>i).filter(m=>G.edges.every(([i,j])=>!(m>>i&1&&m>>j&1)));
 const results=[];
 for(const [k,c] of p.cases.entries()){
  const D=c.directions,T=D.map(i=>H[i]),Y=c.neighbors,v=c.dual;
  check(eq(D,k===0?[0,2]:[0,1,2])&&eq(Y,[[0,532],[D.length-1,265]]),'registered physical adjacency observations');
  const A=m=>G.R.map((_,i)=>2*(m>>i&1)).concat(T.map(a=>2*+(!(m&a))),Y.map(([i,a])=>+(!(m&T[i])||!(m&a))));
  check(v.length===11+D.length+2&&v.every(z=>Number.isInteger(z)&&z>0),'positive row multipliers');
  const score=m=>sum(A(m).map((e,i)=>e*v[i])),M=Math.max(...legal.map(score)),Z=2*sum(v),sites=legal.filter(m=>score(m)===M),N=sites.length;
  check(eq(sites,c.supply.map(z=>z[0]))&&v.length===N,'entire tight support');
  const w=c.supply.map(z=>z[1]),K=sum(w),d=k===0?20:21;
  check(K===(k===0?59:62)&&M*K===Z*d&&w.reduce(gcd)===1,'degree ratio');
  const B=v.map((_,i)=>sites.map(m=>A(m)[i])), determinant=Number(det(B));
  check(determinant!==0&&B.every(row=>sum(row.map((e,i)=>e*w[i]))===2*d),'unique positive primitive supply');
  const possible=(i,j)=>!(sites[i]&sites[j]),capacity=sites.map((_,i)=>sum(w.map((z,j)=>possible(i,j)?z:0)));
  check(capacity.every(z=>z>=d),'available degree');
  const F=new Set(),forced=[];
  for(let i=1;i<N;i++)for(let j=0;j<i;j++)if(possible(i,j)&&capacity[i]>d&&capacity[j]>d){
   const l=sites.findIndex((_,l)=>capacity[l]===d&&possible(i,l)&&possible(j,l));
   if(l>=0){F.add(i*N+j);forced.push([sites[j],sites[i],sites[l]]);}
  }
  const E=(i,j)=>possible(i,j)&&!F.has(Math.max(i,j)*N+Math.min(i,j));
  check(sites.every((m,i)=>sum(w.map((z,j)=>E(i,j)?z:0))===d),'all remaining edges forced');
  check(sites.every((m,i)=>G.R.every((r,j)=>(m>>j&1)===+E(i,sites.indexOf(r)))),'actual marking');
  check(Y.every(([i,a])=>E(sites.indexOf(T[i]),sites.indexOf(a))),'both physical neighbor conditions realized');
  const edges=[];for(let j=0;j<N;j++)for(let i=0;i<j;i++)if(E(i,j)){
   check(sites.every((_,l)=>!(E(i,l)&&E(j,l))),'triangle-free');edges.push([i,j]);}
  const half=characterize(sites,w,edges);
  check(half.energy[0]===(k===0?242:280)&&half.energy[1]===4*K*K&&half.components.length===4&&half.components.every(c=>c.length===(k===0?1:2))&&half.maximal_faces.length===4&&half.maximal_faces.every(f=>f.dimension===k),'complete minimizer locus');
  results.push({directions:D,dual:v,score_bound:M,coefficient_sum:Z/2,determinant,sites,weights:w,degree:d,total:K,all_forced_non_edges:forced,edges:edges.map(([i,j])=>[sites[i],sites[j]]),half});
 }
 return{schema:p.schema,models:results};
}
const G=read('./verified-jin.json');
console.log(JSON.stringify(analyze(G.data??G,read('./double-neighbor-input.json')),null,2));
