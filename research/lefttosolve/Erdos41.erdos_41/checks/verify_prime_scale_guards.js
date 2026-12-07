'use strict';
// Run with node verify_prime_scale_guards.js
function insist(ok,msg){if(!ok)throw Error(msg);}
function isPrime(n){for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>1;}
function oldDiffs(a){const s=new Set();for(const u of a)for(const v of a)if(u!==v)s.add(u-v);return [...s];}
function rng(seed){let a=seed>>>0;return ()=>{a=(Math.imul(1664525,a)+1013904223)>>>0;return a/4294967296;};}
const mod=(x,p)=>((x%p)+p)%p;
function build(p,F,seed,includeAll){
  insist(isPrime(p),'prime');const forbidden=oldDiffs(F),D=forbidden.length, V=new Uint8Array(p),root=new Int32Array(p);
  for(let t=1;t<=(p-1)/2;t++){const r=2*(t*t%p)%p;V[r]=1;root[r]=t;}
  const raw=new Uint8Array(p),chosen=[],W=new Uint8Array(p),rand=rng(seed);
  for(let r=0;r<p;r++)if(V[r] && (includeAll || rand()<(p<1000?0.38:1/(4*(D+1)))))raw[r]=1;
  for(let r=0;r<p;r++)if(raw[r]&&!forbidden.some(g=>raw[mod(r+g,p)])){chosen.push(r);W[r]=1;}
  for(const r of chosen)for(const d of forbidden)insist(!W[mod(r+d,p)],'old-gap collision');
  let min=Infinity,edges=0,guards=0,checkedShifts=0;
  for(let v=1;v<=Math.floor(p/16);v++){
    if(forbidden.includes(v))continue;
    let candidates=0;for(let r=0;r<p-v;r++)candidates+=V[r]*V[r+v];
    insist(8*candidates>=p,'unwrapped quadratic lower bound');
    let count=0;for(const r of chosen)if(r+v<p && W[r+v])count++;
    min=Math.min(min,count);edges+=count;guards+=Math.floor((count+2)/3);checkedShifts++;
  }
  const lower=p/(512*(D+1)**2);
  if(min<lower)return null;
  return {p,F,chosen,root,V,min,edges,guards,checkedShifts};
}
function integerAudit(P,F,full){
 const {p,chosen,root}=P, bp=BigInt(p),B=64n*bp,L=65536n*bp**3n;
 const cent=x=>{const z=(x%bp+bp)%bp;return z>(bp-1n)/2n?z-bp:z;};
 const upper=t=>B**2n*cent(t)+B*cent(t**3n), core=[], extras=[];
 const base=t=>L+upper(t)+(t*t%bp);
 if(full)for(let t=1n;t<=(bp-1n)/2n;t++)core.push(base(t));
 for(const r of chosen){
   const t=BigInt(root[r]), y=t*t%bp, site=L+upper(-t)+4n*bp+BigInt(r)-y;
   insist(base(t)+site===2n*L+4n*bp+BigInt(r),'integer guard lift');
   extras.push(site);
 }
 if(!full)return 0;
 const E=[...core,...extras], pairResidues=new Map();
 for(let i=0;i<E.length;i++)for(let j=i;j<E.length;j++){
   const z=E[i]+E[j],r=Number(z%bp); if(!pairResidues.has(r))pairResidues.set(r,[]);pairResidues.get(r).push(z);
 }
 const barrier=B*B-2n*B*bp-12n*bp;
 for(const list of pairResidues.values()){
   list.sort((a,b)=>a<b?-1:a>b?1:0);
   for(let i=1;i<list.length;i++)insist(list[i]-list[i-1]>=barrier,'prime-multiple separation');
 }
 const A=[...F.map(BigInt),...E],sums=new Set();
 for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){
   const t=A[i]+A[j]+A[k];insist(!sums.has(t),'three-term collision');sums.add(t);
 }
 return sums.size;
}
const specs=[[127,[0],true,true],[251,[0,1],false,true],[10007,[0,1],false,false],
  [32749,[0,1],false,false],[65521,[0,1,4],false,false]];
const result=[];
for(const [p,F,fullV,fullTriples] of specs){
 let P=null,seed=1;for(;seed<=200&&!P;seed++)P=build(p,F,seed,fullV);
 insist(P!==null,'no finite simultaneous certificate at '+p);
 const checkedTriples=integerAudit(P,F,fullTriples);
 result.push({p,seed:seed-1,oldSites:F.length,activeTags:P.chosen.length,checkedShifts:P.checkedShifts,
   minimumRepresentations:P.min,tagPairs:P.edges,disjointLowerTotal:P.guards,checkedTriples});
}
console.log(JSON.stringify(result));