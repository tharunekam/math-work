'use strict';
function assert(value,msg) { if(!value) throw Error(msg); }
function triples(a) {
  const m=new Map();
  for(let i=0;i<a.length;++i) for(let j=i;j<a.length;++j) for(let k=j;k<a.length;++k){
    const x=a[i]+a[j]+a[k];
    if(m.has(x)) return null;
    m.set(x,[i,j,k]);
  }
  return m;
}
function pairs(a) {
  const p=[];
  for(let i=0;i<a.length;++i) for(let j=i;j<a.length;++j) p.push(a[i]+a[j]);
  return p;
}
const stats={smallSets:0,nonzeroLags:0,constructionSizes:[],constructedTriples:0};
function small(a,max){
  const T=triples(a); if(!T) return;
  ++stats.smallSets;
  const n=a.length, P=pairs(a), gaps=new Set(), R=new Map(), S=new Map();
  for(const x of a)for(const y of a) if(x!==y)gaps.add(x-y);
  for(const x of P)for(const y of P) if(x!==y)R.set(x-y,1+(R.get(x-y)||0));
  for(const [x,u] of T)for(const [y,v] of T)
    if(x!==y && u.some(z=>v.includes(z))) S.set(x-y,1+(S.get(x-y)||0));
  for(const [h,r] of R){
    ++stats.nonzeroLags;
    if (gaps.has(h)) assert(S.get(h)===n*(n+1)/2,'gap classification');
    else {
      assert(3*r<=2*n+1,'nongap capacity');
      assert(S.get(h)===n*r,'nongap exact classification');
    }
  }
  for(let x=a[a.length-1]+1;x<=max;++x)small([...a,x],max);
}
function constructed(L) {
  const base=BigInt(1000*L), U=base**BigInt(L+3), W=U*base*base;
  const e=Array.from({length:L+1},(_,i)=>base**BigInt(i+1));
  const b=[],c=[];
  for(let i=0;i<L;++i){
    b.push(-2n*e[i+1]+BigInt(2*i+1)-U);
    c.push(2n*(e[i]+e[i+1])-BigInt(2*i)+U);
  }
  const a=[...e,...b,...c].map(z=>z+W);
  const T=triples(a);
  assert(T && T.size===a.length*(a.length+1)*(a.length+2)/6,'construction B3');
  const set=new Set(a);
  assert(a.every(x=>!set.has(x+1n)),'construction gap');
  const P=new Set(pairs(a));
  let r=0,shared=0;
  for(const x of P) if(P.has(x+1n)) ++r;
  for(const [x,u] of T){const v=T.get(x+1n);if(v && u.some(z=>v.includes(z))) ++shared;}
  assert(r>=2*L-1 && 3*r<=2*a.length+1 && shared===r*a.length,'construction lower bound');
  stats.constructionSizes.push([a.length,r,shared]);stats.constructedTriples+=T.size;
}
small([0],24);
for(const L of [2,3,5,8,13,20,30])constructed(L);
console.log(JSON.stringify(stats));
