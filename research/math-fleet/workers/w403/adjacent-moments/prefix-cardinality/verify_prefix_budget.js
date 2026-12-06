"use strict";

function check(condition,message) {
  if (!condition) throw new Error(message);
}

function power(e) {
  return 1n << BigInt(e);
}

function factorial(n) {
  let result=1n;
  for (let i=2;i<=n;i+=1) result*=BigInt(i);
  return result;
}

function exponents(mask) {
  const output=[];
  let e=0;
  while (mask>0n) {
    if (mask&1n) output.push(e);
    mask>>=1n;
    e+=1;
  }
  return output;
}

function sum(xs) {
  return xs.reduce((a,b)=>a+b,0);
}

function moments(xs,d) {
  let row=Array(xs.length+d+2).fill(1n);
  for (const e of xs) {
    const old=row;
    row=old.slice(0,-1).map((x,i)=>x+BigInt(i)*power(e)*old[i+1]);
  }
  return row[d];
}

function budget(t,c,R) {
  const k=2*R+2;
  const mask=t.reduce((value,e)=>value+power(e),0n);
  const P=exponents(3n*mask%power(k));
  const h=Math.max(0,c-P.length);
  const cost=sum(P)+k*h+h*(h-1)/2;
  const ordinaryLower=factorial(c)*power(cost);
  const exceptionalLeading=factorial(t.length+2)/2n*power(sum(t));
  const valid=P.length<=c &&
    (power(R)-1n)*ordinaryLower<power(R)*exceptionalLeading;
  return {P,h,cost,valid};
}

function makeRuns(start,lengths,gaps) {
  const runs=[];
  let pos=start;
  for (let i=0;i<lengths.length;i+=1) {
    const run=Array.from({length:lengths[i]},(_,j)=>pos+j);
    runs.push(run);
    pos+=lengths[i]+(gaps[i]||0);
  }
  return runs;
}

function twoRuns(a,b) {
  const t=makeRuns(0,[a,b],[1]).flat();
  const p=[0];
  for (let j=2;j<a;j+=1) p.push(j);
  for (let j=a+2;j<=a+b;j+=1) p.push(j);
  p.push(a+b+2);
  const x=t.reduce((v,e)=>v+power(e),0n);
  const actual=exponents(3n*x);
  check(JSON.stringify(actual)===JSON.stringify(p),"two-run digit identity");
  check(p.length===a+b-1 && sum(p)-sum(t)===b,"two-run count and offset sum");
  const squareSum=xs=>xs.reduce((v,e)=>v+power(2*e),0n);
  let difference=squareSum(p)-6n*squareSum(t)-3n*x*x;
  if (difference<0n) difference=-difference;
  let valuation=0;
  while ((difference&1n)===0n) {
    difference >>= 1n;
    valuation+=1;
  }
  check(valuation===(a===2?3:a===3?5:4),"second-order valuation");
  return {t,p,valuation};
}

function verifyPrefixBudget() {
  let twoRunProfiles=0;
  let checkedCardinalities=0;
  let exactResiduals=0;
  for (let a=2;a<=24;a+=1) for (let b=1;b<=24;b+=1) {
    const n=a+b;
    if (n<5 || n%2===0) continue;
    const {t,p,valuation}=twoRuns(a,b);
    for (const shift of [0,2,7]) {
      const R=n+1+shift;
      const translated=t.map(e=>R+e);
      const prefix=p.map(e=>R+e);
      const result=budget(translated,n,R);
      check(result.P.length===n-1 && !result.valid,"one-hole budget contradiction");
      check(result.cost-sum(translated)===R+b+2,"one-hole exponent gain");
      for (let c=1;c<=n+4;c+=2) {
        check(!budget(translated,c,R).valid,"all tested odd cardinalities");
        checkedCardinalities+=1;
      }
      const y=moments(translated,3);
      const q=moments(prefix,1);
      const vpower=power(2*R+valuation);
      check(y>q && (y-q)%vpower===0n && ((y-q)/vpower)%2n===1n,
        "exact next forced weight");
      exactResiduals+=1;
      twoRunProfiles+=1;
    }
  }
  let disjointProfiles=0;
  let forcedCardinalities=0;
  for (let count=2;count<=7;count+=1) {
    const limit=1<<(count-1);
    for (let gapMask=1;gapMask<limit;gapMask+=1) {
      if (gapMask&(gapMask<<1)) continue;
      for (let shape=0;shape<(1<<count);shape+=1) {
        const lengths=Array.from({length:count},(_,j)=>2+((shape>>j)&1));
        const n=sum(lengths);
        if (n%2===0) continue;
        const gaps=Array.from({length:count-1},(_,j)=>((gapMask>>j)&1)?1:2);
        const R=n+sum(gaps)+2;
        const runs=makeRuns(R,lengths,gaps);
        const exceptional=runs.flat();
        const k=gaps.filter(gap=>gap===1).length;
        const result=budget(exceptional,n,R);
        check(result.P.length===n-k,"disjoint-pair count");
        check(result.cost>=sum(exceptional)+n,"disjoint-pair exponent gain");
        check(!result.valid,"disjoint-pair budget");
        for (const c of [n,n+2,n+4]) {
          check(!budget(exceptional,c,R).valid,"larger ordinary support excluded");
          forcedCardinalities+=1;
        }
        disjointProfiles+=1;
      }
    }
  }
  const witness=[7,8,9,11,13];
  const residualExample=[];
  for (let lower=0;lower<=7;lower+=1) residualExample.push(budget(witness,3,lower).valid);
  check(residualExample.every(Boolean),"an unresolved mask profile survives");
  return {
    result:"passed",
    arithmetic:"BigInt",
    twoRunProfiles,
    checkedCardinalities,
    exactResiduals,
    disjointProfiles,
    forcedCardinalities,
    residualExample:{T:witness,ordinaryCardinality:3,lowerExponents:[0,7]},
    scope:"Finite replay of the universal written proof and the native generic budget formulas. The example satisfies the residual inequalities only."
  };
}

if (typeof module!=="undefined") module.exports={verifyPrefixBudget};
if (typeof require!=="undefined" && require.main===module) {
  console.log(JSON.stringify(verifyPrefixBudget(),null,2));
}
