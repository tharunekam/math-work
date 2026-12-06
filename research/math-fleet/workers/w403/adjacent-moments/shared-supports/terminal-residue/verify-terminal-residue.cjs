"use strict";

function integralControl() {
  const degree = 8, rootOrder = 7n;
  const product = Array(degree + 1).fill(0n);
  product[0] = 1n;
  for (let n = 1n; n <= 56n; n++) {
    for (let i = degree; i > 0; i--) product[i] += n * product[i - 1];
  }
  // Keep the common denominator 7 in the exact recurrence b A S' = A' S.
  const numerators = [7n];
  for (let i = 1; i <= degree; i++) {
    let total = 0n;
    for (let j = 1; j <= i; j++) {
      total += ((rootOrder + 1n) * BigInt(j) - rootOrder * BigInt(i))
        * product[j] * numerators[i - j];
    }
    const denominator = rootOrder * BigInt(i);
    if (total % denominator !== 0n) throw Error("unexpected rational denominator");
    numerators.push(total / denominator);
  }
  const expected = [7n,1596n,151886n,7823592n,236256279n,4223738988n,
    42714302420n,214703779632n,368875827712n];
  if (numerators.some((value, i) => value !== expected[i])) throw Error("integer recurrence");
  return {denominator: 7, descending_numerators: numerators.map(String)};
}

function terminalResidueReplay() {
  function mod(n, p) { return ((n % p) + p) % p; }
  function inverse(n, m) {
    let a = mod(n, m), b = m, x = 1, y = 0;
    while (b) {
      const q = Math.floor(a / b);
      [a,b]=[b,a-q*b]; [x,y]=[y,x-q*y];
    }
    if (a !== 1) throw Error("denominator is not invertible");
    return mod(x,m);
  }
  function power(n,e,p) {
    let result=1;
    for (n=mod(n,p); e; e=Math.floor(e/2)) {
      if (e%2) result=result*n%p;
      n=n*n%p;
    }
    return result;
  }
  function lucas(n, k, p) {
    let result=1;
    while (k) {
      const a=n%p,b=k%p;
      if (b>a) return 0;
      for(let j=0;j<b;j++) result=result*(a-j)%p*inverse(j+1,p)%p;
      n=Math.floor(n/p); k=Math.floor(k/p);
    }
    return result;
  }
  function truncMultiply(a,b,p,k) {
    const c=Array(Math.min(a.length+b.length-1,k+1)).fill(0);
    for(let i=0;i<a.length;i++) if(a[i])
      for(let j=0;j<b.length && i+j<=k;j++) if(b[j]) c[i+j]=(c[i+j]+a[i]*b[j])%p;
    return c;
  }
  function check(k,b,p) {
    const q=p-1, g=k*b, s=g%p===1?1:-1;
    if(mod(g-s,p)!==0 || p===2) throw Error("prime or gap condition failed");
    let precision=p;
    while(precision<=k) precision*=p;
    const inverseB=inverse(b,precision),t=mod(((g-s)/p)*inverseB,precision);
    const m=Math.floor(k/q),sign=mod((-1)**m,p);
    const exceptional=k%q===0?sign*lucas(t,m,p)%p:0;
    const coefficient=sign*lucas(mod(t-1,precision),m,p)%p;
    // Direct coefficient check at the original, unshifted 0. Use Frobenius only to take the root.
    let input=[1];
    for(let i=1;i<=g;i++) input=truncMultiply(input,[1,i%p],p,k);
    let root=[1],base=input;
    for(let exp=inverseB;exp;exp=Math.floor(exp/2)){
      if(exp%2) root=truncMultiply(root,base,p,k);
      base=truncMultiply(base,base,p,k);
    }
    const residues=[];
    for(let x=0;x<p;x++) {
      let actual=0;
      for(let j=0;j<=k;j++) actual=(actual*x+(root[j]||0))%p;
      const v=(x+(s===1?1:0))%p;
      const expected=v===0?exceptional:power(v,k,p)*coefficient%p;
      if(actual!==expected) throw Error(JSON.stringify({k,b,p,x,actual,expected}));
      residues.push(actual);
    }
    return residues;
  }
  const primes=[3,5,7,11,13,17,19,23,29,31,37,41,43];
  let parameters=0,residueTests=0;
  for(let k=1;k<=32;k++) for(let b=2;b<=31;b++) for(const p of primes) {
    const r=b*k%p;
    if(r!==1 && r!==p-1) continue;
    check(k,b,p); parameters++; residueTests+=p;
  }
  const examples=[];
  for(const [k,b,p] of [[8,7,3],[8,7,5],[8,7,11],[8,7,19],[16,7,3],[1024,5,3]]) {
    const values=check(k,b,p);
    examples.push({k,b,prime:p,residues:[...new Set(values)].sort((a,b)=>a-b),by_integer_residue:p===3?values:undefined});
  }
  const universal=[];
  for(const k of [16,1024]) {
    const m=k/2;
    let precision=3;
    while(precision<=m) precision*=3;
    const values=new Set();
    for(let t=0;t<precision;t++) values.add(lucas(t,m,3));
    if(JSON.stringify([...values].sort())!==JSON.stringify([0,1])) throw Error("unexpected ternary binomial");
    universal.push({k,m,ternary_m:m.toString(3),precision,all_binomial_values:[...values].sort()});
  }
  return {parameters,residue_tests:residueTests,integer_control:integralControl(),grid:{degree:[1,32],root_order:[2,31],primes},examples,universal};
}

console.log(JSON.stringify(terminalResidueReplay(), null, 2));
