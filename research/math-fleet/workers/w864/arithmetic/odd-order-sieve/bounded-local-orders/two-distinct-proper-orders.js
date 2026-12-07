"use strict";
function primeFactors(x) {
  const factors = [];
  for (let d = 2n; d*d <= x; d += d === 2n ? 1n : 2n) {
    while (x % d === 0n) { factors.push(d); x /= d; }
  }
  if (x > 1n) factors.push(x);
  return factors;
}
function powerMod(x,e,m) {
  let a = 1n;
  for (;e;e>>=1n,x=x*x%m) if(e&1n) a=a*x%m;
  return a;
}
function check(previous) {
  const components = [0n], eligible = [];
  for (let e=1; e<=28; e++) {
    let phi = 3n**BigInt(e)-1n;
    for (let j=1; j<e; j++) if (e%j===0) phi/=components[j];
    components[e]=phi;
    if (e%2===0 || e%3===0) continue;
    for (const p of primeFactors(phi)) {
      if (p%24n!==1n || BigInt(e)%p===0n) continue;
      if (powerMod(3n,BigInt(e),p)!==1n ||
          primeFactors(BigInt(e)).some(r=>powerMod(3n,BigInt(e)/r,p)===1n)) throw Error("order");
      eligible.push({e,p:String(p)});
    }
  }
  if (JSON.stringify(eligible)!==JSON.stringify([{e:13,p:"797161"},{e:19,p:"363889"}])) throw Error("small support");
  const q=[102673n,8233n,131713n,20545698698839917414079969n];
  const local=[31,49,49,217];
  for (let j=0;j<q.length;j++) {
    const e=BigInt(local[j]);
    if(powerMod(3n,e,q[j])!==1n||primeFactors(e).some(p=>powerMod(3n,e/p,q[j])===1n))throw Error("order-235 cofactor");
  }
  const unique=2n*q.reduce((a,b)=>a*b,1n);
  if (previous.maxLocalOrder!==235||previous.allSubsets!=="562949953421312"||previous.passingModuli.length!==1||previous.passingModuli[0]!==String(unique))throw Error("prior enumeration");
  const cases=[];
  for(let mask=1;mask<4;mask++) {
    const C=eligible.reduce((acc,v,j)=>mask&(1<<j)?acc*BigInt(v.p):acc,1n);
    const factors=primeFactors(2n*C-1n);
    let ds=[1n];
    for(const p of factors) ds=[...new Set([...ds,...ds.map(x=>x*p)])];
    const orders=ds.filter(x=>x>235n&&x%2n&&x%3n).sort((a,b)=>a<b?-1:1).map(String);
    cases.push({boundedCofactor:String(C),factorization:factors.map(String),onlyPossibleLargerProperOrders:orders});
  }
  return {secondLargestDistinctProperOrderAtMost:28,eligible,cases,unrestrictedUpperBoundOnLargestProperOrder:"580156238257",originalRootVerdict:null};
}
module.exports={check};
if(require.main===module)console.log(JSON.stringify(check(require("./orders-235.json")),null,2));
