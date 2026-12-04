"use strict";

/*
Exact finite classification of traces in Q(sqrt(D), i), D=2 or 3.
No floating point tests are used. All rational arithmetic is reduced BigInt.

For a nonrational trace with primitive minimal polynomial
A*T^2+B*T+C, A=2 or 3, both conjugates in [-2,2] imply
|B|<=4A and |C|<=4A. The field condition is
B^2-4AC = D*t^2, t a positive integer. The exact root bound is
B^2-4AC <= (4A-|B|)^2. Membership of a norm-one element in
Q(sqrt(D),i) additionally requires 4-T^2 to be a square in Q(sqrt(D)).
*/

function runSmallTraceClassification() {
  const gcd = (a,b) => {
    a=a<0n?-a:a; b=b<0n?-b:b;
    while(b) [a,b]=[b,a%b];
    return a;
  };
  const rat=(n,d=1n)=>{
    if(d===0n) throw Error("zero denominator");
    if(d<0n){n=-n;d=-d;}
    const g=gcd(n,d); return {n:n/g,d:d/g};
  };
  const add=(a,b)=>rat(a.n*b.d+b.n*a.d,a.d*b.d);
  const sub=(a,b)=>rat(a.n*b.d-b.n*a.d,a.d*b.d);
  const mul=(a,b)=>rat(a.n*b.n,a.d*b.d);
  const div=(a,b)=>rat(a.n*b.d,a.d*b.n);
  const sq=a=>mul(a,a);
  const isqrt=n=>{
    if(n<0n) return null;
    if(n<2n) return n;
    let x=n,y=(x+1n)/2n;
    while(y<x){x=y;y=(x+n/x)/2n;}
    return x;
  };
  const sqrtq=a=>{
    if(a.n<0n) return null;
    const n=isqrt(a.n),d=isqrt(a.d);
    return n*n===a.n && d*d===a.d ? rat(n,d) : null;
  };
  const fmt=a=>a.d===1n?String(a.n):String(a.n)+"/"+String(a.d);
  const squareInQuadratic=(D,a,b)=>{
    const norm=sub(sq(a),mul(rat(BigInt(D)),sq(b)));
    const q=sqrtq(norm), witnesses=[];
    if(q) for(const sign of [1n,-1n]){
      const qs=rat(sign*q.n,q.d);
      const u=sqrtq(div(add(a,qs),rat(2n)));
      const v=sqrtq(div(sub(a,qs),rat(BigInt(2*D))));
      if(u&&v) witnesses.push({uAbs:fmt(u),vAbs:fmt(v),normSign:String(sign)});
    }
    return {norm:fmt(norm),square:witnesses.length>0,witnesses};
  };
  const fields=[];
  for(const D of [2,3]){
    const nonrational=[], rational=[];
    let polynomialBoxes=0,reducedFractions=0;
    for(let A=2;A<=3;A++) for(let B=-4*A;B<=4*A;B++)
      for(let C=-4*A;C<=4*A;C++){
        polynomialBoxes++;
        if(gcd(gcd(BigInt(A),BigInt(B)),BigInt(C))!==1n) continue;
        const disc=B*B-4*A*C;
        if(disc<=0 || disc%D!==0) continue;
        const t=isqrt(BigInt(disc/D));
        if(t*t!==BigInt(disc/D)) continue;
        const cap=4*A-Math.abs(B);
        if(disc>cap*cap) continue;
        // T=(-B+t*sqrt(D))/(2*A), 4-T^2=a+b*sqrt(D).
        const a=rat(BigInt(16*A*A-B*B-disc),BigInt(4*A*A));
        const b=rat(BigInt(B)*t,BigInt(2*A*A));
        nonrational.push({A,B,C,t:String(t),a:fmt(a),b:fmt(b),
          ...squareInQuadratic(D,a,b)});
      }
    for(let q=2;q<=3;q++) for(let p=-2*q;p<=2*q;p++){
      if(gcd(BigInt(p),BigInt(q))!==1n) continue;
      reducedFractions++;
      const a=sub(rat(4n),sq(rat(BigInt(p),BigInt(q))));
      rational.push({trace:fmt(rat(BigInt(p),BigInt(q))),a:fmt(a),
        ...squareInQuadratic(D,a,rat(0n))});
    }
    fields.push({D,polynomialBoxes,reducedFractions,
      nonrationalCandidates:nonrational,
      nonrationalPasses:nonrational.filter(x=>x.square),
      rationalCandidates:rational,
      rationalPasses:rational.filter(x=>x.square)});
  }
  return {status:"EXHAUSTIVE_WITHIN_PROVED_FINITE_BOUNDS",
    arithmetic:"reduced BigInt rationals; exact integer square roots",
    leadingCoefficientRange:[2,3],fields};
}
if(typeof module!=="undefined" && typeof require!=="undefined" && require.main===module)
  console.log(JSON.stringify(runSmallTraceClassification(),null,2));
