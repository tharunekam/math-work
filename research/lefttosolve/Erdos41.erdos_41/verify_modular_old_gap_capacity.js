'use strict';

// Run with node verify_modular_old_gap_capacity.js.
function assert(ok, why) { if (!ok) throw Error(why); }
function b3(A) {
  const sums=new Set();
  for(let i=0;i<A.length;i++) for(let j=i;j<A.length;j++) for(let k=j;k<A.length;k++) {
    const s=A[i]+A[j]+A[k]; if(sums.has(s))return false; sums.add(s);
  }
  return true;
}
const counts={rows:0,cases:0,schur:0,translatePairs:0,heavy:0,shortCounterexample:0,sumFreeRealizations:0};
function audit(A) {
  counts.rows++; assert(b3(A),'ordinary row');
  const diffs=new Set();
  for(let i=0;i<A.length;++i) for(let j=i+1;j<A.length;++j) diffs.add(A[j]-A[i]);
  for(let m=1;m<=6;++m) for(let H=1;H<=45;++H) {
    ++counts.cases;
    const G=[];
    for(let d=1;d<=H;++d) if(diffs.has(m*d))G.push(d);
    const S=new Set(G), L=G.length;
    let T=0, triples=0;
    for(let i=0;i<A.length;++i){
      const t=A.slice(i).filter(x=>(x-A[i])%m===0 && x-A[i]<=m*H).length;
      T=Math.max(T,t); triples+=(t-1)*(t-2)/2;
    }
    assert((T-1)*L<=4*H && 2*L<=H+11,'padding and absolute bounds');
    let schur=0;
    for(const g of G){
      const R=G.filter(d=>S.has(g+d)).length, sum=G.filter(d=>S.has(g-d)).length;
      assert(!S.has(2*g),'doubles');
      assert(R<=2*(T-2) && sum<=2*(T-2),'anchored counts');
      assert((R+1)*L<=2*(3*H-g),'two-sided anchor padding');
      schur+=sum; counts.translatePairs+=R;
    }
    const excess=Math.max(0,2*L-H);
    assert(schur===2*triples && 2*schur>=excess*(excess-1),'Schur packing');
    counts.schur+=schur;
    if(2*L>=H) ++counts.heavy;
    if(L>Math.ceil(H/2)) ++counts.shortCounterexample;
  }
}
function visit(A){
  if(A.length>=2)audit(A);
  if(A.length===5)return;
  for(let x=A[A.length-1]+1;x<=22;++x){
    const ext=[...A,x]; if(b3(ext))visit(ext);
  }
}
visit([0]);
audit([0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826]);
for(let mask=1;mask<1<<13;++mask){
  const G=Array.from({length:13},(_,i)=>i+1).filter(x=>mask&(1<<(x-1)));
  const S=new Set(G);
  if(G.some(x=>G.some(y=>S.has(x+y))))continue;
  const m=7, H=13, M=6*m*H+1;
  const A=G.flatMap((g,i)=>[M*4**(i+1),M*4**(i+1)+m*g]);
  assert(b3(A),'two-point realization');
  for(let d=1;d<=H;++d)
    assert(A.some(x=>A.includes(x+m*d))===S.has(d),'realized initial old gaps');
  ++counts.sumFreeRealizations;
}
assert(counts.shortCounterexample>0,'eventual qualifier exercised');
console.log(JSON.stringify(counts));
