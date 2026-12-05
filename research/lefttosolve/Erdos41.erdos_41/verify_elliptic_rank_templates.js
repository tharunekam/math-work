"use strict";

// Exact elliptic-curve replay. All field arithmetic is reduced BigInt arithmetic.
function gcd(a,b) {
  if (a<0n) a=-a;
  if (b<0n) b=-b;
  while (b) [a,b]=[b,a%b];
  return a;
}
function rat(n,d=1n) {
  if (!d) throw Error("zero denominator");
  if (d<0n) {n=-n;d=-d;}
  const g=gcd(n,d); return [n/g,d/g];
}
const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const neg=a=>[-a[0],a[1]];
const sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]);
const same=(a,b)=>a[0]===b[0] && a[1]===b[1];
const key=(a)=>a[0]+"/"+a[1];
const cube=a=>mul(mul(a,a),a);
function certificate(d,r,p,T,requested) {
  const u=T,v=T+d*p,w=T+d,S=u+v+w,P=u*v*w;
  const A=648n*S*P-27n*S**4n;
  const B=11664n*P**2n-1944n*S**3n*P+54n*S**6n;
  const x=-u*v, y=u*v*v;
  const Q=[rat(36n*x+3n*S*S),rat(108n*(2n*y+S*x+P))];
  function valid([x,y]) {return same(mul(y,y),add(add(cube(x),mul(rat(A),x)),rat(B)));}
  function groupAdd(U,V) {
    const [x,y]=U,[xx,yy]=V;
    const slope=same(x,xx) ?
      div(add(mul(rat(3n),mul(x,x)),rat(A)),mul(rat(2n),y)) : div(sub(yy,y),sub(xx,x));
    const nx=sub(sub(mul(slope,slope),x),xx);
    return [nx,sub(mul(slope,sub(x,nx)),y)];
  }
  if (!valid(Q)) throw Error("curve model");
  const two=groupAdd(Q,Q);
  if (two[0][1]%p !== 0n) throw Error("nonintegral-double certificate");
  let pt=Q;
  const all=new Set(),family=[],multiples=[];
  for (let j=1; family.length<requested && j<99; j+=2) {
    if (!valid(pt)) throw Error("group law");
    const x=div(sub(pt[0],rat(3n*S*S)),rat(36n));
    const y=div(sub(sub(div(pt[1],rat(108n)),mul(rat(S),x)),rat(P)),rat(2n));
    const triple=[div(mul(x,x),y),neg(div(y,x)),neg(div(rat(P),x))]
      .map(z=>sub(rat(S),mul(rat(2n),z)));
    if (!same(triple.reduce(add,rat(0n)),rat(S)) ||
        !same(triple.map(cube).reduce(add,rat(0n)),rat(S**3n-24n*P)))
      throw Error("moment mismatch");
    if (triple.every(z=>z[0]>0n && gcd(z[1],d)===1n && (z[0]-r*z[1])%d===0n) &&
        triple.every(z=>!all.has(key(z))) && new Set(triple.map(key)).size===3) {
      family.push(triple);multiples.push(j);triple.forEach(z=>all.add(key(z)));
    }
    if (family.length<requested) pt=groupAdd(pt,two);
  }
  if (family.length<requested) throw Error("insufficient exact triples for sample");
  let denominator=1n;
  for (const row of family) for (const z of row)
    denominator=denominator/gcd(denominator,z[1])*z[1];
  let H=denominator;
  while ((H-1n)%d) H+=denominator;
  const ranks=family.map(row=>row.map(([a,b])=>(H*a/b-r)/d));
  const expectedLinear=ranks[0].reduce((x,y)=>x+y,0n);
  const shiftedCube=t=>t.reduce((sum,x)=>sum+(d*x+r)**3n,0n);
  const expectedCubic=shiftedCube(ranks[0]);
  let lo=ranks[0][0],hi=lo;
  for (const t of ranks) {
    if (t.reduce((x,y)=>x+y,0n)!==expectedLinear || shiftedCube(t)!==expectedCubic)
      throw Error("integer rank invariant");
    for (const n of t) { if (n<lo) lo=n;if(n>hi) hi=n; }
  }
  return {d:Number(d),r:Number(r),initialT:Number(T),multiples,disjointRanks:all.size,
    commonDenominatorDigits:String(H).length,minimumDigits:String(lo).length,
    relativeNumeratorPerMillion:Number(1000000n*(hi-lo)/lo)};
}
const report=[certificate(1n,0n,5n,101n,8),certificate(3n,1n,5n,61n,7),
  certificate(7n,-2n,5n,131n,5)];
if(typeof console!=="undefined") console.log(JSON.stringify(report));
