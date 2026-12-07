"use strict";
function det(A){
  if(A.length===0)return 1n;
  return A[0].reduce((s,x,j)=>s+(j%2?-x:x)*det(A.slice(1).map(r=>r.filter((_,k)=>k!==j))),0n);
}
function trial(row,maxDegree){
  const fibers=new Map(),axes=maxDegree-1,G=Array.from({length:axes},()=>Array(axes).fill(0n));
  const w=[0,1,2,3].map(i=>row.filter((_,j)=>j%4===i));
  let pairs=0,words=0;
  for(const a of w[0])for(const b of w[1])for(const c of w[2])for(const d of w[3]){
    const t=[a,b,c,d],sum=a+b+c+d,xs=t.map(BigInt);
    const moments=Array.from({length:axes},(_,j)=>xs.reduce((s,t)=>s+t**BigInt(j+2),0n));
    const f=fibers.get(sum)||[];
    for(const r of f){
      if(t.some(x=>r.word.includes(x)))throw new Error("nonprimitive rainbow comparison");
      const delta=moments.map((v,i)=>v-r.m[i]);
      for(let j=0;j<axes;j++)for(let k=0;k<axes;k++)G[j][k]+=delta[j]*delta[k];
      pairs++;
    }
    f.push({word:t,m:moments});fibers.set(sum,f);words++;
  }
  const minors=Array.from({length:axes},(_,j)=>det(G.slice(0,j+1).map(r=>r.slice(0,j+1))));
  if(!minors.every(x=>x>0n))throw new Error("singular Gram matrix at rank "+row.length);
  return {rank:row.length,roleSizes:w.map(v=>v.length),words,attainedPhysicalSums:fibers.size,
    unorderedComparisons:pairs,axes:Array.from({length:axes},(_,j)=>j+2),positiveLeadingPrincipalMinors:minors.map(String)};
}
function audit(rows){return rows.cases.map(r=>trial(r.row,r.row.length===16?3:5));}
if(typeof require!=="undefined"&&require.main===module)
  console.log(JSON.stringify(audit(require("./receipts/physical-four-relation-lattices.json")),null,2));
