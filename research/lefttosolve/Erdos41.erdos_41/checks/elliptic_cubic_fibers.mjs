// Exact rational test of the elliptic parameterization, its seed and integral fibers.
import assert from "node:assert/strict";

function gcd(a,b) {
  while (b !== 0n) [a,b]=[b,a%b];
  return a<0n ? -a : a;
}
function rat(n,d=1n) {
  n=BigInt(n); d=BigInt(d);
  assert(d!==0n);
  const g=gcd(n,d);
  return d<0n ? [-n/g,-d/g] : [n/g,d/g];
}
const plus=(a,b)=>rat(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
const minus=(a,b)=>rat(a[0]*b[1]-a[1]*b[0],a[1]*b[1]);
const times=(a,b)=>rat(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const zero=rat(0), two=rat(2), three=rat(3);
function model([x,y,z]) {
  const u=x+y,v=y+z,w=z+x,s=u+v+w,p=u*v*w;
  return {s,p,A:rat(s*s),B:rat(8n*p*s),C:rat(16n*p*p),
    point:[rat(-4n*p,u),rat(4n*p*(v-w),u)]};
}
function checkCurve(E,[x,y]) {
  const cubic=plus(times(plus(times(plus(x,E.A),x),E.B),x),E.C);
  assert(eq(times(y,y),cubic));
}
function add(E,R,S) {
  if(R===null) return S;
  if(S===null) return R;
  const [x,y]=R,[z,w]=S;
  if(eq(x,z)&&eq(plus(y,w),zero)) return null;
  const slope=eq(x,z)
    ? div(plus(times(plus(times(three,x),times(two,E.A)),x),E.B),times(two,y))
    : div(minus(w,y),minus(z,x));
  const u=minus(minus(minus(times(slope,slope),E.A),x),z);
  const v=minus(times(slope,minus(x,u)),y);
  checkCurve(E,[u,v]);
  return [u,v];
}
function recover(E,[X,Y]) {
  const U=div(rat(-4n*E.p),X), sumVW=minus(rat(E.s),U), diffVW=div(minus(zero,Y),X);
  const V=div(plus(sumVW,diffVW),two),W=minus(sumVW,V);
  return [div(minus(plus(U,W),V),two),div(minus(plus(U,V),W),two),div(minus(plus(V,W),U),two)];
}
function fiber(base,m,r,length,lo,hi) {
  const E=model(base);
  const points=[];
  let R=null;
  for(let k=1;k<=length;k++){
    R=add(E,R,E.point);
    assert(R!==null);
    if(R[0][0]===0n) continue;
    const abc=recover(E,R);
    if(!abc.every(([a,b])=>lo*b<a && a<hi*b && gcd(b,m)===1n && (a-r*b)%m===0n)) continue;
    points.push(abc);
  }
  let D=1n;
  for(const abc of points) for(const [,b] of abc) D=(D/gcd(D,b))*b;
  let T=D;
  while(T%m!==1n%m) T+=D;
  const unordered=new Set();
  let first,third;
  for(const abc of points){
    const indices=abc.map(([a,b])=>{ assert(T*a%b===0n); const u=T*a/b-r; assert(u%m===0n);return u/m; });
    const s1=indices.reduce((a,b)=>a+b,0n), s3=indices.reduce((a,b)=>a+(m*b+r)**3n,0n);
    first??=s1; third??=s3; assert.equal(s1,first);assert.equal(s3,third);
    unordered.add(indices.sort((a,b)=>a<b?-1:a>b?1:0).join(","));
  }
  return {base:base.map(String), modulus:Number(m), tested:length, returning:points.length,
    distinctTriples:unordered.size, denominatorDigits:String(D).length};
}

const seed=model([2n,3n,6n]);
assert.deepEqual(seed.point,[rat(-288),rat(288)]);
const Q=add(seed,seed.point,seed.point), R=add(seed,Q,seed.point);
assert.deepEqual(Q,[rat(3456),rat(-217440)]);
assert.deepEqual(R,[rat(-45652,169),rat(1650384,2197)]);
assert(eq(plus(times(rat(9),R[0]),rat(3n*seed.s**2n)),rat(-165480,169)));
const examples=[fiber([2n,3n,6n],1n,0n,20,0n,10n),fiber([7n,12n,17n],5n,2n,25,0n,30n),fiber([8n,11n,17n],3n,2n,24,0n,30n)];
for(const e of examples) assert(e.distinctTriples>=2);
console.log(JSON.stringify(examples));
