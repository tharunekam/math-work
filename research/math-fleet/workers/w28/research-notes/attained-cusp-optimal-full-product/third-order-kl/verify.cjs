"use strict";
const assert=require("node:assert/strict");
function fact(n) { return n<2 ? 1 : n*fact(n-1); }
function choose(n,k) { return fact(n)/(fact(k)*fact(n-k)); }
// Polynomials in Euler gamma, zeta(2), zeta(3), stored as exponent triples.
function mul(A,B) {
  const out={};
  for(const [a,x] of Object.entries(A)) for(const [b,y] of Object.entries(B)) {
    const k=a.split(",").map((z,i)=>Number(z)+Number(b.split(",")[i])).join(",");
    out[k]=(out[k]||0)+x*y;
  }
  return out;
}
function plus(...xs) {
  const out={};for(const [c,A] of xs) for(const [k,x] of Object.entries(A)) out[k]=(out[k]||0)+c*x;
  return Object.fromEntries(Object.entries(out).filter(([k,v])=>v));
}
const one={"0,0,0":1},ga={"1,0,0":1},ng={"1,0,0":-1};
const g2x2={"2,0,0":1,"0,1,0":1},g3x3={"3,0,0":-1,"1,1,0":-3,"0,0,1":-2};
const sixAlpha=[{"0,0,0":6},{"1,0,0":-6},plus([3,g2x2],[3,mul(ng,ng)]),
    plus([2,g3x3],[3,mul(ng,g2x2)],[1,mul(ng,mul(ng,ng))])];
const reciprocal=[one,ga,{"2,0,0":1,"0,1,0":-1},{"3,0,0":1,"1,1,0":-3,"0,0,1":2}];
const sixG=sixAlpha.map((_,k)=>plus(...Array.from({length:k+1},(_,j)=>
    [choose(k,j),mul(reciprocal[j],sixAlpha[k-j])])));
assert.deepEqual(sixG,[{"0,0,0":6},{},{"0,1,0":-3},{"0,0,1":8}]);

function primes(lo,n) {
  const result=[];
  for(let a=lo+1;result.length<n;a++) {
    let ok=true;for(let b=2;b*b<=a;b++) if(a%b===0){ok=false;break;}
    if(ok) result.push(a);
  }
  return result;
}
function kl(q,a) {
  return (q ? q*Math.log(q/a):0)+(q<1 ? (1-q)*Math.log((1-q)/(1-a)):0);
}
function add([n,d],a,b) {
  const top=n*b+a*d, bot=d*b;let x=top,y=bot;
  while(y){const r=x%y;x=y;y=r;}return [top/x,bot/x];
}
function run(Y,k) {
  const ps=primes(Y,k), bp=ps.map(BigInt), orig=ps.map(p=>1/p), D=bp.reduce((a,b)=>a*b,1n);
  const yes=Array(k).fill(0n),grp=new Map(),weights=[],hitMask=[];
  let A=0n;
  for(let m=0;m<1<<k;m++) {
    let a=1n,b=1n,w=1n;
    for(let j=0;j<k;j++) {
      if((m>>j)&1){a*=bp[j]-1n;b*=bp[j];}else w*=bp[j]-1n;
    }
    const hit=BigInt(Y)*a>=BigInt(Y-1)*b;
    const id=m&((1<<(k>>1))-1);const g=grp.get(id)||[0n,0n];g[1]+=w;
    if(hit){A+=w;g[0]+=w;for(let j=0;j<k;j++) if((m>>j)&1) yes[j]+=w;}
    grp.set(id,g);weights.push(w);hitMask.push(hit);
  }
  const q=yes.map(v=>Number(v)/Number(A)),u=q.map((v,i)=>(v+orig[i])/2);
  let actual=0;for(let m=0;m<weights.length;m++) if(hitMask[m]) {
    const mass=Number(weights[m])/Number(A);let lp=0;
    for(let j=0;j<k;j++) lp+=((m>>j)&1) ? Math.log(u[j]):Math.log1p(-u[j]);
    actual+=mass*(Math.log(mass)-lp);
  }
  const gain=q.reduce((s,v,i)=>s+kl(v,orig[i]),0);
  const expected=-Math.log(Number(A)/Number(D))-gain+q.reduce((s,v,i)=>s+kl(v,u[i]),0);
  assert(Math.abs(actual-expected)<1e-11);
  for(let j=0;j<k;j++) assert(yes[j]*bp[j]<=A);
  let lhs=[0n,1n],rhs=[0n,1n];
  for(let j=k>>1;j<k;j++) lhs=add(lhs,(yes[j]*bp[j]-A)**2n,D*D*(bp[j]-1n));
  for(const [h,w] of grp.values()) rhs=add(rhs,h*(w-h),w*D);
  assert(lhs[0]*rhs[1]<=rhs[0]*lhs[1]);
  return {Y,k,denominator:String(D),hitNumerator:String(A),hitStates:hitMask.filter(Boolean).length};
}
const cases=[[11,13],[37,15],[83,14],[101,12]].map(z=>run(...z));
console.log(JSON.stringify({exactSixExpGammaG:sixG,cases},null,2));
