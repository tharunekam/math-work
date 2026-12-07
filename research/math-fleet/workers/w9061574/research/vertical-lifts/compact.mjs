import { readFileSync } from 'node:fs';

function auditCompact(classes, parameters, previous) {
  function check(value, message) { if (!value) throw new Error(message); }
  function gcd(x, y) { while (y) [x,y]=[y,x%y]; return x; }
  function power(x, n, m) {
    let y=1n;
    for (x%=m; n; n/=2n) {
      if (n%2n) y=y*x%m;
      x=x*x%m;
    }
    return y;
  }
  function inverse(a,m) {
    let b=m, u=1, v=0;
    while (b) {
      const q=Math.floor(a/b);
      [a,b]=[b,a%b];
      [u,v]=[v,u-q*v];
    }
    check(a===1, "noninvertible branching index");
    return ((u%m)+m)%m;
  }
  let nodes=0, depth=0;
  function cover(rows,level=0) {
    nodes++; depth=Math.max(depth,level);
    if (rows.some(([,e])=>e===1)) return true;
    if (!rows.length) return false;
    const candidates=[2,3,5,7,11,13,17,19];
    const weights=candidates.map(q=>rows.reduce((s,[,e])=>s+(e%q===0?1/e:0),0));
    const high=Math.max(...weights);
    check(high>0,"no branch divisor");
    const q=candidates[weights.indexOf(high)];
    for (let j=0;j<q;j++) {
      const next=[];
      for (const [a,e] of rows) {
        if (e%q===0) {
          if (a%q===j) next.push([(a-j)/q,e/q]);
        } else {
          const r=((a-j)*inverse(q,e))%e;
          next.push([(r+e)%e,e]);
        }
      }
      if (!cover(next,level+1)) return false;
    }
    return true;
  }

  const seed=BigInt(previous.seed), M=BigInt(previous.modulus);
  const n=BigInt(parameters.baseRoot), P=BigInt(parameters.verticalPeriod);
  const Q=BigInt(parameters.rootModulus);
  let H=M;
  while (gcd(H,6n)>1n) H/=gcd(H,6n);
  check(H===BigInt(parameters.oldPrimeToSix), "old modulus mismatch");
  check(n%6n===1n && n%H===seed%H, "base root mismatch");
  check(n>M && n<Q, "base root range");
  check(P>0n && gcd(P,7n)===1n, "7 divides the period");
  let freshProduct=1n, exactP=1n, biggest=1n, oldCount=0;
  const rows=[];
  for (const [mode,a,e,ds,ts] of classes) {
    check(Number.isSafeInteger(a) && Number.isSafeInteger(e) && e>0 && a>=0 && a<e,
      "invalid exponent class");
    const d=BigInt(ds), t=BigInt(ts);
    check(d>1n && d<n && gcd(d,6n)===1n, "invalid divisor");
    if (mode==="old") {
      check(H%d===0n, "old divisor missing from prior modulus");
      oldCount++;
    } else {
      check(mode==="direct" && gcd(d,M*freshProduct)===1n, "fresh divisors overlap");
      freshProduct*=d;
    }
    check(power(2n,BigInt(e),d)===1n, "invalid exponent period");
    check((power(n,7n,d)*power(3n,49n,d)*power(2n,BigInt(a),d)+1n)%d===0n,
      "base divisibility failed");
    check(t>0n && t%7n!==0n && P%t===0n && power(3n,t,d)===1n,
      "invalid row-wise period bound");
    exactP=exactP/gcd(exactP,t)*t;
    if (d>biggest) biggest=d;
    rows.push([a,e]);
  }
  check(Q===6n*H*freshProduct, "root progression modulus mismatch");
  check(P===exactP && biggest===BigInt(parameters.maxDivisor), "global parameters mismatch");
  check(cover(rows), "uncovered exponent");
  return {rows:classes.length, oldDivisors:oldCount, freshDivisors:classes.length-oldCount,
    baseL:49, degree:7, coveringNodes:nodes, maximumDepth:depth,
    distinctExponentPeriods:new Set(rows.map(r=>r[1])).size,
    maximumExponentPeriod:Math.max(...rows.map(r=>r[1])),
    rootDigits:n.toString().length, rootModulusDigits:Q.toString().length,
    commonThreePeriodDigits:P.toString().length, maximumDivisorDigits:biggest.toString().length,
    arbitraryPrescribedVertical:true, wholeRootProved:false};
}

const read = path => JSON.parse(readFileSync(new URL(path,import.meta.url),'utf8'));
console.log(JSON.stringify(auditCompact(read('./compact-classes.json'),
  read('./compact-parameters.json'), read('../fifth-cover/c4-verified.json')), null, 2));
