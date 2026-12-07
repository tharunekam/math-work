"use strict";
// Integer-valued multiplicative weights. Finite inequalities are checked by
// multiplying through positive denominators; the audit uses no floating sums.
function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
function lcm(a,b) { return a/gcd(a,b)*b; }
function factors(n) {
  const out=[];
  for(let p=2;p*p<=n;++p) if(n%p===0) {
    let a=0; while(n%p===0) { n/=p; ++a; } out.push([p,a]);
  }
  if(n>1) out.push([n,1]);
  return out;
}
function ceilLogTwo(n) {
  let v=1,b=0; while(v<n) {v*=2;++b;} return b;
}
function binNumber(w) { let j=0; while(w>=2n){w/=2n;++j;} return j; }
function replay(n,Y,A) {
  const weights=Array(n+1).fill(1n), classes=new Map(), primeWeights=new Map();
  function weight(p) {
    return BigInt(p<=Y ? 1 : Math.max(1,Math.floor(A/ceilLogTwo(p))));
  }
  let U=0n, denominator=1n;
  for(let d=1;d<=n;++d) {
    for(const [p] of factors(d)) {
      weights[d]*=weight(p);
      primeWeights.set(p,weight(p));
    }
    U+=weights[d]**2n; denominator=lcm(denominator,weights[d]);
    const j=binNumber(weights[d]);
    if(!classes.has(j)) classes.set(j,[]);
    classes.get(j).push(d);
  }
  let left=U, right=BigInt(n);
  for(const [p,w] of primeWeights) {
    left*=BigInt(p);right*=BigInt(p)+w*w-1n;
  }
  if(left>right) throw Error("squarefree expansion bound failed");
  const cap=n*n, loads=Array(cap+1).fill(0n);
  for(let d=1;d<=n;++d) for(let h=d;h<=cap;h+=d) loads[h]+=denominator/weights[d];
  let Vnum=0n,worstH=0;
  for(let h=1;h<=cap;++h) {
    if(loads[h]>Vnum) {Vnum=loads[h];worstH=h;}
    // The factorized unrestricted divisor sum at every h dominates its exact
    // restriction to d<=n. Include divisors above n in this comparison only.
    let numer=1n,denom=1n;
    for(const [p,a] of factors(h)) {
      const w=weight(p); numer*=w+BigInt(a); denom*=w;
    }
    if(loads[h]*denom>numer*denominator) throw Error("divisor product failure");
  }
  const summary=[];
  for(const [j,rows] of classes) {
    const counts=new Uint16Array(cap+1);
    for(const d of rows) for(let h=d;h<=cap;h+=d) ++counts[h];
    let k=0;for(const c of counts) k=Math.max(k,c);
    const integerProfile=BigInt(k*k*rows.length);
    const Vweight=2n**BigInt(j);
    if(BigInt(rows.length)*Vweight**2n>U) throw Error("bin cardinality failure");
    if(BigInt(k)*denominator>2n*Vweight*Vnum) throw Error("bin divisor failure");
    if(integerProfile*denominator**2n>4n*U*Vnum**2n) throw Error("product failure");
    summary.push({bin:j,rows:rows.length,kappa:k,kappaSquaredTimesRows:Number(integerProfile)});
  }
  const g=gcd(Vnum,denominator);
  return {n,Y,A,horizon:cap,checkedDifferences:cap,U:U.toString(),V:[(Vnum/g).toString(),
    (denominator/g).toString()],worstH,bins:summary};
}
function main() {
  return {checks:[[20,2,7],[59,2,11],[97,4,19],[127,4,21],
    [251,5,29],[398,5,31]].map(x=>replay(...x))};
}
if(require.main===module) process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports={replay};
