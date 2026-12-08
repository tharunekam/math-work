"use strict";
function audit(){
 const C2=n=>n*(n-1)/2,C3=n=>n*(n-1)*(n-2)/6;
 const comb=(n,k)=>{let a=[];const walk=(i,v)=>{if(v.length===k){a.push(v);return}for(let j=i;j<=n-(k-v.length);j++)walk(j+1,[...v,j])};walk(0,[]);return a};
 const rank=rows=>{const piv=new Map();for(let z of rows)while(z){const k=z.toString(2).length-1;if(piv.has(k))z^=piv.get(k);else{piv.set(k,z);break}}return piv.size};
 const valid=(a,b,c)=>a+c>=2&&b+c>=2&&a+b>=1;
 const exc=(a,b,c)=>a+c<=3&&b+c<=3&&a+b<=2;
 const bit=(x,i)=>Number(x>>BigInt(i)&1n);
 const counts={localPatterns:0,nonexceptionalPatterns:0,exceptionalPatterns:0,localRows:0,rawRankChecks:0,arbitraryCases:0,arbitraryMixedRows:0,arbitraryKernelDimensions:0,maximumExtraPoints:0,dependentPairSpans:0};
 function local(ts){
  const r=ts.length, E=comb(r,2), ei=new Map(E.map((e,i)=>[e.join(),i]));
  const w=(i,j,c)=>1n<<BigInt(2*ei.get([Math.min(i,j),Math.max(i,j)].join())+c);
  const p=(i,j,c)=>(ts[i]>>c&1)*(ts[j]>>c&1);
  const D=(i,j,k)=>{let z=0n;for(let c=0;c<2;c++){if(p(i,k,c)^p(j,k,c))z^=w(i,j,c);if(p(i,j,c))z^=w(i,k,c)^w(j,k,c)}return z};
  const M=(i,j,k,l)=>{let z=0n;for(let c=0;c<2;c++)for(const [a,b,d,e] of [[i,k,j,l],[i,l,j,k],[j,k,i,l],[j,l,i,k]])if(p(d,e,c))z^=w(a,b,c);return z};
  const rows=[];for(const [i,j,k] of comb(r,3))rows.push(D(i,j,k),D(i,k,j));
  for(const [i,j,k,l] of comb(r,4))rows.push(M(i,j,k,l),M(i,k,j,l),M(i,l,j,k));
  counts.localRows+=rows.length;
  return 2*E.length-rank(rows);
 }
 function space(r){
  const E=comb(r,2),m=E.length,pol=comb(m,2),ei=new Map(E.map((e,i)=>[e.join(),i])),pi=new Map(pol.map((e,i)=>[e.join(),i]));
  const e=(i,j)=>ei.get([Math.min(i,j),Math.max(i,j)].join());
  const q=(i,j)=>i===j?0n:1n<<BigInt(pi.get([Math.min(i,j),Math.max(i,j)].join()));
  const wedge=(a,b,n,es)=>es.reduce((z,[i,j],k)=>z|(BigInt((bit(a,i)*bit(b,j))^(bit(a,j)*bit(b,i)))<<BigInt(k)),0n);
  const T=(a,b,c)=>{const u=wedge(a,b,r,E),v=wedge(a,c,r,E),w=wedge(b,c,r,E);return wedge(u,v,m,pol)^wedge(u,w,m,pol)^wedge(v,w,m,pol)};
  const P=x=>E.reduce((z,[i,j],k)=>z|(BigInt(bit(x,i)*bit(x,j))<<BigInt(k)),0n);
  const basis=comb(r,3).map(([i,j,k])=>T(1n<<BigInt(i),1n<<BigInt(j),1n<<BigInt(k)));
  const K=[...basis,...comb(r,4).map(([i,j,k,l])=>q(e(i,j),e(k,l))^q(e(i,k),e(j,l))^q(e(i,l),e(j,k)))];
  function check(extras){
    const points=[...Array.from({length:r},(_,i)=>1n<<BigInt(i)),...extras];
    const all=comb(points.length,3).map(([i,j,k])=>T(points[i],points[j],points[k]));
    const separate=[...basis,...extras.flatMap(x=>E.map(([i,j])=>T(1n<<BigInt(i),1n<<BigInt(j),x)))];
    const ps=extras.map(P),h=rank(ps),hp=ps.flatMap(p=>Array.from({length:m},(_,i)=>wedge(1n<<BigInt(i),p,m,pol)));
    const d=h*m-h*(h+1)/2;
    if(rank(hp)!==d)throw Error("wedge dimension");
    const inter=d+K.length-rank([...K,...hp]);
    const expect=C3(r)+d-inter;
    if(rank(K)!==K.length||rank(basis)!==C3(r)||rank(all)!==expect||rank(separate)!==expect)throw Error("arbitrary formula");
    counts.rawRankChecks++;counts.arbitraryMixedRows+=all.length-separate.length;counts.arbitraryKernelDimensions+=inter;counts.maximumExtraPoints=Math.max(counts.maximumExtraPoints,extras.length);if(h<extras.length)counts.dependentPairSpans++;
    return expect;
  }
  return {check};
 }
 for(let r=3;r<=6;r++)for(let z=0;z<=r;z++)for(let a=0;a<=r-z;a++)for(let b=0;b<=r-z-a;b++){
  const c=r-z-a-b;if(!valid(a,b,c))continue;
  const ts=[...Array(z).fill(0),...Array(a).fill(1),...Array(b).fill(2),...Array(c).fill(3)];
  const n=exc(a,b,c)?4:3;
  if(local(ts)!==n)throw Error("local certificate");
  const x=ts.reduce((v,t,i)=>v|(BigInt(t&1)<<BigInt(i)),0n),y=ts.reduce((v,t,i)=>v|(BigInt(t>>1&1)<<BigInt(i)),0n);
  if(space(r).check([x,y])!==C3(r)+2*C2(r)-n)throw Error("independent raw certificate");
  counts.localPatterns++;if(n===3)counts.nonexceptionalPatterns++;else counts.exceptionalPatterns++;
 }
 // Independent checks of the general identity, including dependent pair-incidence spans.
 let seed=20261208;const next=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 for(let r=3;r<=8;r++){
  const s=space(r);
  const pool=Array.from({length:1<<r},(_,i)=>i).filter(x=>x&&(x&(x-1)));
  for(let j=0;j<60;j++){
   const n=1+next()%Math.min(12,pool.length), ex=[];
   while(ex.length<n){const x=BigInt(pool[next()%pool.length]);if(!ex.includes(x))ex.push(x)}
   s.check(ex);counts.arbitraryCases++;
  }
  if(r<=5){s.check(pool.map(BigInt));counts.arbitraryCases++}
 }
 return counts;
}
if(require.main===module)console.log(JSON.stringify(audit()));
module.exports=audit;
