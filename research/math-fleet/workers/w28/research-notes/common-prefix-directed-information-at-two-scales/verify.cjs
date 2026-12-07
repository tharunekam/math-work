"use strict";
const assert=require("node:assert/strict");
function primeList(N){const ps=[];for(let j=2;j<=N;j++)if(ps.every(p=>j%p!==0))ps.push(j);return ps;}
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function frac(a,b){const d=gcd(a,b);return String(a/d)+"/"+String(b/d);}
function run(center,P,T,Ys){
 const [n,d]=center.map(BigInt),ps=primeList(T),k=ps.filter(p=>p<=P).length;
 const masks=2**ps.length,obs=2**k,rows=Ys.map(()=>Array(obs).fill(0n));
 const low=Array(obs);let total=0n;
 function classOf(a,b,Y){const y=BigInt(Y),u=n*(y+1n),v=d*y;
  if(a*v<b*u)return -1;
  if(a*d*y*y>b*n*(y+1n)**2n)return 1;
  return 0;
 }
 for(let mask=0;mask<masks;mask++){let a=1n,b=1n,w=1n,ap=1n,bp=1n;
  for(let i=0;i<ps.length;i++){const p=BigInt(ps[i]);if(mask&(1<<i)){a*=p-1n;b*=p;if(i<k){ap*=p-1n;bp*=p;}}else w*=p-1n;}
  const prefix=mask&(obs-1);low[prefix]=classOf(ap,bp,Ys[0]);total+=w;
  for(let j=0;j<2;j++)if(classOf(a,b,Ys[j])===0)rows[j][prefix]+=w;
 }
 assert.equal(total,ps.reduce((x,p)=>x*BigInt(p),1n));
 const totals=rows.map(r=>r.reduce((x,y)=>x+y,0n));assert(totals.every(x=>x>0n));
 const below=rows.map(r=>r.reduce((s,x,i)=>s+(low[i]<0?x:0n),0n));
 assert.equal(below[0],0n);const middle=rows.map((r,j)=>frac(r.reduce((s,x,i)=>s+(low[i]===0?x:0n),0n),totals[j]));
 return {center,P,T,Ys,masks,prefixMasks:obs,coarseHit:frac(totals[0],total),fineHit:frac(totals[1],total),
  interiorCoarseShellProbabilities:middle,finePrefixBelowCoarseLower:frac(below[1],totals[1])};
}
const rows=[[[3,4],19,53,[20,70]],[[5,8],23,53,[16,64]],[[7,10],19,47,[12,60]],[[2,3],23,53,[14,70]]].map(p=>run(...p));
assert(rows.some(r=>r.finePrefixBelowCoarseLower!=="0/1"));
console.log(JSON.stringify(rows,null,2));
