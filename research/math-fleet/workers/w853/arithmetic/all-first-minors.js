'use strict';

// Return the permanent and every first-deletion minor of the path-distance matrix.
// A balanced suffix depends on the labeled slots only through their two color counts.
function allFirstMinors(n) {
  if (!Number.isInteger(n) || n < 1) throw Error('positive matrix order required');
  const base=n+2;
  const key=(r,a,b)=>(r*base+a)*base+b;
  const memo=Array.from({length:2*n},()=>new Map());
  function suffix(stage,r,a,b) {
    const i=Math.floor(stage/2),column=stage%2, c=r-column;
    if (r<0 || a<0 || a>r || b<0 || b>c || r>n-i || c>n-i-column) return 0n;
    if (i===n) return r===0 ? 1n : 0n;
    const cache=memo[stage], k=key(r,a,b);
    if (cache.has(k)) return cache.get(k);
    const x=BigInt(i), next=stage+1;
    let z;
    if (!column) {
      z=suffix(next,r+1,a+1,b)-x*suffix(next,r+1,a,b);
      if(b)z+=BigInt(b)*x*suffix(next,r,a,b-1);
      if(c>b)z+=BigInt(c-b)*suffix(next,r,a,b);
    } else {
      z=suffix(next,r,a,b+1)-x*suffix(next,r,a,b);
      if(a)z+=BigInt(a)*x*suffix(next,r-1,a-1,b);
      if(r>a)z+=BigInt(r-a)*suffix(next,r-1,a,b);
    }
    cache.set(k,z);
    return z;
  }
  function dotSuffix(states,i) {
    let value=0n;
    for (const [k,z] of states) {
      if(!z)continue;
      const b=k%base,t=(k-b)/base,a=t%base,r=(t-a)/base;
      value+=z*suffix(2*i,r,a,b);
    }
    return value;
  }
  // A missing row is already fixed. One future column will be skipped.
  // The relaxed count uses an upper bound on future endpoints so every valid
  // incomplete matching survives; impossible continuations vanish in the suffix.
  function advance(states,pos,row,balance) {
    const next=new Map(),x=BigInt(pos),newBalance=balance+(row?1:-1);
    function add(r,a,b,z) {
      if(!z || r>n-pos || r-newBalance>n-pos) return;
      const k=key(r,a,b);
      next.set(k,(next.get(k)||0n)+z);
    }
    for (const [k,z] of states) {
      if(!z)continue;
      const b=k%base,t=(k-b)/base,a=t%base,r=(t-a)/base,c=r-balance;
      if(row) {
        add(r+1,a+1,b,z);add(r+1,a,b,-x*z);
        if(b)add(r,a,b-1,BigInt(b)*x*z);
        if(c>b)add(r,a,b,BigInt(c-b)*z);
      } else {
        add(r,a,b+1,z);add(r,a,b,-x*z);
        if(a)add(r-1,a-1,b,BigInt(a)*x*z);
        if(r>a)add(r-1,a,b,BigInt(r-a)*z);
      }
    }
    return next;
  }
  let prefix=new Map([[0,1n]]);
  const P=suffix(0,0,0,0), C=Array.from({length:n},()=>Array(n));
  for(let i=0;i<=Math.floor((n-1)/2);i++) {
    // Immediately before each prospective missing column, the defect cancels
    // the usual one-endpoint excess. Thus these states suit a balanced suffix.
    let beforeCol=prefix;
    for(let j=i;j<n-i;j++) {
      const value=dotSuffix(beforeCol,j+1);
      C[i][j]=value; C[j][i]=value; C[n-1-i][n-1-j]=value; C[n-1-j][n-1-i]=value;
      if(j+1<n-i)beforeCol=advance(advance(beforeCol,j,false,0),j+1,true,-1);
    }
    prefix=advance(advance(prefix,i,true,0),i,false,1);
  }
  for (let i=0;i<n;i++) {
    let laplace=0n;
    for(let j=0;j<n;j++)laplace+=BigInt(Math.abs(i-j))*C[i][j];
    if(laplace!==P)throw Error('first-minor Laplace check at row '+i);
  }
  return {P,C};
}
module.exports={allFirstMinors};
