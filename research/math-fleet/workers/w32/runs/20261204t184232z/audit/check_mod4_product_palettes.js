"use strict";
function popcount(n) { let c=0; while(n){n&=n-1;c++;} return c; }
function exhaustiveProductPalettes(m) {
  if(m!==4) throw new Error("This exhaustive diagnostic is scoped to modulus 4.");
  const n=m*m, count=1<<n, full=count-1;
  const sizes=new Uint8Array(count);
  for(let a=1;a<count;a++) sizes[a]=sizes[a&(a-1)]+1;
  const rows=[], violations=[];
  for(let dm=1;dm<(1<<m);dm++){
    const k=popcount(dm), neighbors=new Uint32Array(n);
    for(let a=0;a<n;a++) for(let b=0;b<n;b++){
      const dx=(a%m)-(b%m), dy=Math.floor(a/m)-Math.floor(b/m);
      const d=((dx*dy)%m+m)%m;
      if(dm&(1<<d))neighbors[a]|=1<<b;
    }
    const common=new Uint32Array(count);common[0]=full;
    let best=0,bestA=0,bestB=0;
    for(let am=1;am<count;am++){
      const bit=am&-am, index=31-Math.clz32(bit);
      const bm=common[am]=common[am^bit]&neighbors[index];
      const product=sizes[am]*sizes[bm];
      if(product>best){best=product;bestA=am;bestB=bm;}
    }
    const proposedBound=m*m*k*k;
    if(best>proposedBound) violations.push({dm,k,best,proposedBound,bestA,bestB});
    rows.push({palette:Array.from({length:m},(_,i)=>i).filter(i=>dm&(1<<i)),k,maxCardinalityProduct:best,proposedBound,exampleAMask:bestA,exampleBMask:bestB});
  }
  return {modulus:m,pointUniverse:n,nonemptyPalettes:(1<<m)-1,nonemptyAMasksPerPalette:count-1,scope:"Exact finite diagnostic only; this is not a general ring theorem or a Lean verification.",rows,violations};
}
console.log(JSON.stringify(exhaustiveProductPalettes(4),null,2));
