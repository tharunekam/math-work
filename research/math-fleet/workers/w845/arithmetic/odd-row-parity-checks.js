"use strict";

// Each equation constrains only negative-sign bits of the five odd rows.
// A true full flat product must satisfy it. No formal assumptions on even rows
// are needed beyond the existence of an integer series in x².
function makeOddParityChecks(N) {
  if (!Number.isInteger(N) || N < 1 || N > 201 || N % 2 === 0)
    throw Error("require a supported odd horizon");
  const weights = [1,3,5,7,9], L=(N+1)/2;
  function partitions(ks) {
    const a=Array(N+1).fill(0); a[0]=1;
    for(const k of ks) for(let n=k;n<=N;++n) a[n]+=a[n-k];
    return a;
  }
  const support=partitions([1,2,3,4,5,6,7,8,9]).map(x=>x%2);
  const q=partitions(weights), pivots=new Map(), checks=[];
  // Column n is the sign flip at degree n of the output, normalized at n=0.
  for(let m=0;m<L;++m) {
    let left=0n, transform=1n<<BigInt(m);
    for(let j=0;j<=m;++j) {
      if(support[2*j+1] && q[2*(m-j)]%2) left^=1n<<BigInt(2*j+1);
      if(j && support[2*j] && q[2*(m-j)+1]%2) left^=1n<<BigInt(2*j);
    }
    while(left) {
      const key=left&-left, old=pivots.get(key);
      if(!old)break;
      left^=old.left; transform^=old.transform;
    }
    if(left)pivots.set(left&-left,{left,transform});
    else checks.push(transform);
  }
  function defect(a,m) {
    let d=0;
    for(let j=0;j<=m;++j)
      d+=a[2*(m-j)+1]*support[2*j]-a[2*(m-j)]*support[2*j+1];
    return d;
  }
  function parity(value) {
    for (const shift of [128n,64n,32n,16n,8n,4n,2n,1n])value^=value>>shift;
    return Number(value&1n);
  }
  let base=0n;
  for(let m=0;m<L;++m) {
    const d=defect(q,m);
    if(d%2!==0)throw Error("bad unsigned parity");
    if((d/2)%2!==0)base|=1n<<BigInt(m);
  }
  const result=checks.map(check=>({negativeParity:parity(check&base),terms:[]}));
  for(const k of weights) {
    const other=partitions(weights.filter(j=>j!==k));
    for(let j=1;k*j<=N;++j) {
      const d=k*j, changed=Array(N+1).fill(0);
      for(let n=d;n<=N;++n)changed[n]=other[n-d]%2;
      let rhs=0n;
      for(let m=0;m<L;++m)if(defect(changed,m)%2!==0)rhs|=1n<<BigInt(m);
      for(let i=0;i<checks.length;++i)
        if(parity(checks[i]&rhs))result[i].terms.push([k,j]);
    }
  }
  return result;
}

if(typeof module!=="undefined")module.exports={makeOddParityChecks};
