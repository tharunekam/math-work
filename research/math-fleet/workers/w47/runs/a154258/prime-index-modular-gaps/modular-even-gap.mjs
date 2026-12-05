// Run with node modular-even-gap.mjs; every assertion uses exact integer arithmetic.
function check(ok, msg) { if (!ok) throw new Error(msg); }
function fib(n) {
  const f = [0n, 1n];
  for (let i=2; i<=n; ++i) f.push(f[i-1]+f[i-2]);
  return f;
}
function mod(x, m) { return (x % m + m) % m; }
function rawPeriod(m) {
  let a=0n,b=1n; const f = [];
  do { f.push(a); [a,b]=[b,(a+b)%m]; } while (a!==0n || b!==1n);
  return f;
}
function actualShifts(fs, m) {
  const a = new Set(fs), b = new Set(fs.map(z => z*z%m)), shifts = new Set();
  for (const x of a) for (const y of b) shifts.add((x+y)%m);
  return shifts;
}
function combined(k) {
  const f=fib(2*k+1), e=f[2*k], odd=f[2*k+1];
  const lo=f[2*k-1]+f[k-2]**2n, hi=f[2*k-1]+f[k-1]**2n, d=f[k]*f[k-3];
  check(d===hi-lo && lo===f[2*k-3]+f[k]**2n, "shared endpoints");
  const fs=rawPeriod(e), actual=actualShifts(fs,e), signed=new Set();
  for(let i=0;i<2*k;++i) for(let j=0;j<=k;++j) {
    signed.add((f[i]+f[j]**2n)%e);
    if(i%2===0) signed.add(mod(-f[i]+f[j]**2n,e));
  }
  check(signed.size===actual.size && [...signed].every(x=>actual.has(x)), "even reduction");
  check(actual.has(lo) && actual.has(hi), "even endpoints");
  const order=[...actual].sort((a,b)=>a<b?-1:a>b?1:0), starts=[];
  for(let i=0;i<order.length;++i) {
    const gap=mod(order[(i+1)%order.length]-order[i],e);
    check(gap<=d, "larger even cyclic gap");
    if(gap===d) starts.push(order[i]);
  }
  check(starts.length===1 && starts[0]===lo, "even uniqueness");
  const other = actualShifts(rawPeriod(odd), odd);
  check(other.has(lo) && other.has(hi) && other.has(odd-hi) && other.has(odd-lo), "odd endpoints");
  check([...other].every(x=>!(lo<x&&x<hi)&&!(odd-hi<x&&x<odd-lo)), "odd gaps");
  return {k, evenModulus:String(e), oddModulus:String(odd), lower:String(lo),
          upper:String(hi), width:String(d), evenPeriod:fs.length,
          distinctEvenShifts:actual.size, largestEvenGaps:starts.length};
}
function enclosure() {
  const D=10000n, l=6179n,h=6182n;
  check(l*89n<=55n*D && 55n*D<=h*89n &&
        l*(D+h)<=D*D && D*D<=h*(D+l), "ratio induction");
  const A=[[l,h],[D-h,D-l],[2n*l-D,2n*h-D],[2n*D-3n*h,2n*D-3n*l],[0n,5n*h-3n*D]];
  const B=[[4468n,4476n],[1704n,1712n],[648n,657n],[0n,253n]];
  const nums=[[D,D],[l,h],[D-h,D-l],[0n,2n*h-D]];
  const denLo=D*(D+2n*l),denHi=D*(D+2n*h);
  for(let j=0;j<B.length;++j) {
    check(B[j][0]*denHi<=D*nums[j][0]**2n &&
          D*nums[j][1]**2n<=B[j][1]*denLo,"square enclosure "+j);
  }
  const surviving=[];
  for(let i=0;i<A.length;++i) for(let j=0;j<B.length;++j) for(const u of [1,-1]) {
    if(u<0&&(i===0||i===2)) continue;
    const a=A[i],b=B[j],lo=(u>0?a[0]:-a[1])+b[0],hi=(u>0?a[1]:-a[0])+b[1];
    for(const [low,up,wrap] of [[6800n,7920n,0],[-3200n,-2080n,1]]) {
      if(lo<=up && hi>=low) surviving.push([i+1,j,u,wrap]);
    }
  }
  const expected=[[1,1,1,0],[1,2,1,0],[2,1,-1,1],[2,2,-1,1],[3,0,1,0]];
  check(JSON.stringify(surviving)===JSON.stringify(expected),"even survivor table");
  const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=(a,b)=>[a[0]-b[1],a[1]-b[0]];
  const a5=[5n*l-3n*D,5n*h-3n*D],zero=[0n,0n],one=[D,D];
  const lo=plus(A[0],B[2]),hi=plus(A[0],B[1]);
  const left=[zero,a5,B[1],plus(a5,B[1]),plus(A[3],B[1]),plus(A[2],B[1]),
              B[0],plus(a5,B[0]),A[0],lo];
  const right=[hi,minus(one,A[3]),plus(minus(one,A[3]),B[2]),one];
  for(const chain of [left,right]) for(let i=1;i<chain.length;++i) {
    check(chain[i-1][1]<chain[i][0] && chain[i][1]-chain[i-1][0]<950n, "chain "+i);
  }
  check(6800n<lo[0] && hi[1]<7920n && hi[0]-lo[1]>950n, "largest gap bounds");
  return {denominator:Number(D), ordinaryBands:A.map(x=>x.map(Number)),
          squareBands:B.map(x=>x.map(Number)),surviving,
          lowerChain:left.map(x=>x.map(Number)),upperChain:right.map(x=>x.map(Number))};
}
const result={rationalCertificate:enclosure(),pairedModuli:[4,5,6,7,8,9,10,11,13,17,31,53,101].map(combined)};
console.log(JSON.stringify(result,null,2));
