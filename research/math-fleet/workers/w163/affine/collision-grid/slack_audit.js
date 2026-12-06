"use strict";
function slackAudit(){
  let seed=419163;
  function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n}
  const stats={cases:0,commonDirections:0,nonzeroBound:0,exactSlack:0,strictPositiveBound:0,quotientPairs:0};
  const check=(x,m)=>{if(!x)throw Error(m)};
  function test(A,B,n){
    const N=new Map(),r=new Map();
    for(const a of A)for(const b of B){const s=a^b;if(!N.has(s))N.set(s,new Set());r.set(s,(r.get(s)||0)+1);for(const c of A)N.get(s).add(c^b);for(const d of B)N.get(s).add(a^d)}
    const delta=new Map([...N].map(([s,U])=>[s,U.size-A.length-B.length+r.get(s)]));
    const total=[...delta.values()].reduce((a,b)=>a+b,0);
    const SA=new Set(A),SB=new Set(B);
    for(let h=1;h<n;h++){
      if(!A.some(a=>SA.has(a^h))||!B.some(b=>SB.has(b^h)))continue;
      const q=x=>Math.min(x,x^h),C=new Set(),P=new Set(),D=new Set(),Q=new Set();
      for(const a of A)(SA.has(a^h)?C:P).add(q(a));
      for(const b of B)(SB.has(b^h)?D:Q).add(q(b));
      const Bmax=new Map();let badA=0,badB=0,localSum=0;
      for(const c of C)for(const d of D){
        const t=q(c^d),PC=new Set([...P].map(p=>q(p^c))),QD=new Set([...Q].map(p=>q(p^d))),CC=new Set([...C].map(p=>q(p^c))),DD=new Set([...D].map(p=>q(p^d)));
        const aOnly=[...PC].filter(x=>!QD.has(x)&&!DD.has(x)).length;
        const bOnly=[...QD].filter(x=>!PC.has(x)&&!CC.has(x)).length;
        const both=[...PC].filter(x=>QD.has(x)).length;
        const L=2*aOnly+2*bOnly+both;
        badA+=[...PC].filter(x=>!DD.has(x)).length;
        badB+=[...QD].filter(x=>!CC.has(x)).length;
        const s0=t,s1=t^h;
        check(delta.has(s0)&&delta.has(s1),"missing lift");
        check(delta.get(s0)+delta.get(s1)>=L,"local slack");
        Bmax.set(t,Math.max(Bmax.get(t)||0,L));localSum+=L;stats.quotientPairs++;
      }
      const lb=[...Bmax.values()].reduce((a,b)=>a+b,0);
      check(total>=lb,"global slack");
      check(lb*Math.min(C.size,D.size)>=Math.max(badA,badB),"averaged slack");
      stats.commonDirections++;stats.nonzeroBound+=+(lb>0);stats.exactSlack+=+(lb===total);
      if(total>0&&lb>0)stats.strictPositiveBound++;
    }
    stats.cases++;
  }
  const subsets=[];for(let m=1;m<256;m++)subsets.push(Array.from({length:8},(_,i)=>i).filter(i=>(m>>i)&1));
  for(let i=0;i<12000;i++){const A=subsets[rnd(subsets.length)],B=subsets[rnd(subsets.length)];test(A,B,8)}
  const subset=(n,k)=>{const a=Array.from({length:n},(_,i)=>i);for(let i=a.length-1;i>0;i--){const j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k)};
  for(let i=0;i<1500;i++){const n=i<1000?16:32;test(subset(n,1+rnd(n)),subset(n,1+rnd(n)),n)}
  return stats;
}
console.log(JSON.stringify(slackAudit(),null,2));
