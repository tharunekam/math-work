// Validate the natural-power budgets without constructing exponentially large sets.
function isqrt(x) {
  if (x < 2n) return x;
  let hi = 1n << BigInt((x.toString(2).length + 1) >> 1);
  for (;;) {
    const next = (hi + x/hi) / 2n;
    if (next >= hi) return hi;
    hi = next;
  }
}
const unit = 1000000000000000000n, lower = isqrt(2n*unit*unit)-unit;
if ((lower+unit)*(lower+unit) > 2n*unit*unit) throw new Error("square root floor");
const cases = [];
for (let t=3n; t<=11n; t++) cases.push([t-2n,2n*t,"registered"]);
let a=0n,b=1n;
for(let j=0;j<9;j++){if(a*unit < lower*b) cases.push([a,b,"continued fraction"]);[a,b]=[a+2n*b,2n*a+5n*b];}
// Additional rational exponents with small or decimal denominators.
for(const [p,q] of [[1,4],[3,8],[5,13],[9,23],[41,100],[4142,10000],[414213,1000000]])
  cases.push([BigInt(p),BigInt(q),"near critical"]);
let count=0,maxHeight=0n,fit=0;
for(const [p,q,kind] of cases) {
  const gap=q*lower-p*unit;
  if(gap<=0n) throw new Error("rational outside range");
  let T=40n*q*unit/gap+1n;
  if(T<100000n) T=100000n;
  const universal = 120n*q*q+1n;
  if((120n*q*q+1n)*gap<=40n*q*unit) throw new Error("quadratic threshold");
  if(kind==="registered" && (T!==100000n || universal>100000n)) throw new Error("common height");
  if(kind==="registered") fit++;
  for(const k of [T,T+1n,T+9n,T+1000n,2n*T,3n*T+1n,17n*T,universal<100000n?100000n:universal]) {
    const w=BigInt((k+1n).toString(2).length);
    for(const extra of [0n,k,k/2n,(11n*k+7n)/19n]) {
      const V=k*(k+1n)/2n+extra;
      const L=isqrt(2n*V*V)-V-2n;
      const densityExponent=L-2n-2n*w, cutoff=V+2n*k+4n+w;
      if(p*cutoff>q*densityExponent) throw new Error("stage power");
      if(k>maxHeight)maxHeight=k;
      count++;
    }
  }
}
console.log(JSON.stringify({tested:count,registeredIndices:fit,rationalCases:cases.length,
  largestHeight:maxHeight.toString(),squareRootLowerNumerator:lower.toString(),denominator:unit.toString()}));
