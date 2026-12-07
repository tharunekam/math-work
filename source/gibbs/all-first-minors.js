"use strict";

// First minors of a perturbed path-distance matrix. Omit a row once and move
// the second omission forward, reusing the ordinary prefix and suffix maps.
function allFirstMinors(n, inner) {
  if (!Number.isInteger(n) || n < 2 || n > 100 || !inner.length || inner.length > 7 ||
      inner[0] !== 0 || inner.slice(1).some(v => !Number.isSafeInteger(v) || v < 1 || v >= n)) {
    throw Error("invalid positive band profile");
  }
  const bands = Array.from({length:n}, (_,d) => d < inner.length ? inner[d] : d);
  const corrections = [];
  for (let d=1; d<inner.length; d++)
    if (inner[d] !== d) corrections.push([d,inner[d]-d]);
  const radius = corrections.reduce((a,[d]) => Math.max(a,d),0);
  const masks = 2 ** (radius+1), stride=n+2, square=stride*stride, block=square*stride;
  if (masks*masks*block >= 2**52) throw Error("state exceeds exact integer range");
  const population=Array(masks).fill(0);
  for (let i=1;i<masks;i++) population[i]=population[i>>>1]+(i&1);

  // A reservation made before a deleted endpoint is rejected at that site's
  // own step. The remaining-site bounds allow all still possible completions.
  function transitions(i, key, balance, hasRow, hasCol, output) {
    const flags=Math.floor(key/block), R=Math.floor(flags/masks), C=flags%masks;
    const base=key-flags*block,k=Math.floor(base/square);
    const r=Math.floor(base/stride)%stride,c=base%stride;
    const nextBalance=balance+Number(hasCol)-Number(hasRow), unused=n-1-i;
    function column(MR,MC,K,X,Y,rowFactor) {
      function finish(rr,cc,a,b,f,colFactor) {
        const factor=rowFactor*colFactor;
        if (!factor) return;
        const nr=rr>>>1,nc=cc>>>1,l=a+population[nc]-population[nr]+nextBalance;
        if (a<b || l<f || a+population[nc]>unused || l+population[nr]>unused) return;
        output((nr*masks+nc)*block+(a*stride+b)*stride+f,factor);
      }
      if (!hasCol) {
        if (!(MC&1)) finish(MR,MC,K,X,Y,1);
        return;
      }
      if (MC&1) {finish(MR,MC^1,K,X,Y,1);return;}
      finish(MR,MC,K,X,Y,-i);
      finish(MR,MC,K,X,Y+1,1);
      if (K>X) finish(MR,MC,K-1,X,Y,K-X);
      if (X) finish(MR,MC,K-1,X-1,Y,X*i);
      for (const [d,diff] of corrections)
        if (i+d<n && !(MR & (1<<d))) finish(MR|(1<<d),MC,K,X,Y,diff);
    }
    if (!hasRow) {
      if (!(R&1)) column(R,C,k,r,c,1);
      return;
    }
    if (R&1) {column(R^1,C,k,r,c,1);return;}
    column(R,C,k+1,r,c,-i);
    column(R,C,k+1,r+1,c,1);
    const l=k+population[C]-population[R]+balance;
    if (l>c) column(R,C,k,r,c,l-c);
    if (c) column(R,C,k,r,c-1,c*i);
    for (const [d,diff] of corrections)
      if (i+d<n && !(C & (1<<d))) column(R,C|(1<<d),k,r,c,diff);
  }
  const factors=new Map();
  function scale(value,by) {
    if (by===1) return value;
    if (by===-1) return -value;
    if (!factors.has(by)) factors.set(by,BigInt(by));
    return value*factors.get(by);
  }
  function advance(i, vec, balance, hasRow, hasCol) {
    const next=new Map();
    for (const [key,v] of vec) if (v!==0n) {
      transitions(i,key,balance,hasRow,hasCol,(key2,m) => {
        next.set(key2,(next.get(key2) || 0n)+scale(v,m));
      });
    }
    return next;
  }
  const suffix=Array.from({length:n},()=>new Map());
  function continuation(i,key) {
    if (i===n) return key===0 ? 1n : 0n;
    const memo=suffix[i];
    if (memo.has(key)) return memo.get(key);
    let result=0n;
    transitions(i,key,0,true,true,(j,m) => {result+=scale(continuation(i+1,j),m);});
    memo.set(key,result);
    return result;
  }
  const permanent=continuation(0,0), weights=Array(n).fill(0n), first=[];
  let prefix=new Map([[0,1n]]);
  for (let i=0;i<Math.floor(n/2);i++) {
    let active=advance(i,prefix,0,false,true);
    for (let j=i+1;j<n-i;j++) {
      let minor=0n;
      for (const [key,v] of active) if (v!==0n) {
        transitions(j,key,1,true,false,(out,m) => {
          minor+=v*scale(continuation(j+1,out),m);
        });
      }
      const d=j-i,multiplicity=i+j===n-1 ? 2 : 4;
      first.push({row:i,column:j,value:String(minor)});
      weights[d]+=BigInt(multiplicity*bands[d])*minor;
      if (j+1<n-i) active=advance(j,active,1,true,true);
    }
    prefix=advance(i,prefix,0,true,true);
  }
  if (weights.reduce((x,y)=>x+y,0n)!==BigInt(n)*permanent) throw Error("occupancy sum");
  return {n,inner,permanent:String(permanent),weights:weights.map(String),first,
    cachedSuffixStates:suffix.reduce((total,layer)=>total+layer.size,0)};
}
module.exports={allFirstMinors};
if(require.main===module) {
  const n=Number(process.argv[2]),inner=JSON.parse(process.argv[3]);
  console.log(JSON.stringify(allFirstMinors(n,inner)));
}
