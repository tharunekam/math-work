"use strict";
function equalityAudit(){
  let seed=183163;
  function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n}
  const stats={exhaustive:0,random:0,equality:0,quotientInjective:0,spanAStabilizesB:0,spanBStabilizesA:0,equalityAperiodicCollision:0,strict:0};
  const xorSet=(A,B)=>new Set(A.flatMap(a=>B.map(b=>a^b)));
  const stab=(A,n)=>new Set(Array.from({length:n},(_,i)=>i).filter(h=>A.every(x=>A.includes(x^h))));
  function test(A,B,n){
    const S=xorSet(A,B),sa=stab(A,n),sb=stab(B,n),da=xorSet(A,A),db=xorSet(B,B);
    const common=[...sa].filter(x=>sb.has(x)),c1=[...da].filter(x=>db.has(x)).every(h=>sa.has(h)&&sb.has(h)),c2=[...da].every(h=>sb.has(h)),c3=[...db].every(h=>sa.has(h));
    const neighborhoods=new Map([...S].map(s=>[s,new Set()]));
    for(const a of A)for(const b of B){const s=a^b;for(const c of A)if(c!==a)neighborhoods.get(s).add(c^b);for(const d of B)if(d!==b)neighborhoods.get(s).add(a^d)}
    const twice=[...neighborhoods.values()].reduce((s,x)=>s+x.size,0);
    const bound=S.size*(A.length+B.length-1)-A.length*B.length;
    if(twice<bound||((twice===bound)!==(c1||c2||c3)))throw Error(JSON.stringify({A,B,n,twice,bound,c1,c2,c3}));
    if(twice===bound){stats.equality++;stats.quotientInjective+=+c1;stats.spanAStabilizesB+=+c2;stats.spanBStabilizesA+=+c3;if(common.length===1&&S.size<A.length*B.length)stats.equalityAperiodicCollision++}
    else stats.strict++;
  }
  const n=8,sets=[];for(let mask=1;mask<1<<n;mask++)sets.push(Array.from({length:n},(_,i)=>i).filter(i=>(mask>>i)&1));
  for(const A of sets)for(const B of sets){test(A,B,n);stats.exhaustive++}
  const subset=(n,k)=>{const a=Array.from({length:n},(_,i)=>i);for(let i=a.length-1;i>0;i--){const j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k)};
  for(let i=0;i<6000;i++){const n=i<3000?16:32;const A=subset(n,1+rnd(n)),B=subset(n,1+rnd(n));test(A,B,n);stats.random++}
  return stats;
}
console.log(JSON.stringify(equalityAudit(),null,2));
