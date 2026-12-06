"use strict";

function check(x, label) { if (!x) throw Error(label); }
function pop(x) { let n=0;for(;x;x&=x-1)n++;return n; }
function evalAt(basis,x) {
  return basis.reduce((s,b,i)=>s|((pop(b&x)&1)<<i),0);
}
function spaces(dim) {
  const spaces=[{set:1,basis:[]}],seen=new Set([1]);
  for(let i=0;i<spaces.length;i++){
    const {set,basis}=spaces[i];
    for(let j=1;j<1<<dim;j++) if(!(set&(1<<j))) {
      let next=set;
      for(let v=0;v<1<<dim;v++)if(set&(1<<v))next|=1<<(v^j);
      if(!seen.has(next)){seen.add(next);spaces.push({set:next,basis:basis.concat(j)});}
    }
  }
  return spaces;
}
const S=spaces(4);let independent=0,tested=0,rankDrops=0;
for(const U of S)for(const V of S){
  const a=1<<U.basis.length,b=1<<V.basis.length;
  const cells=new Uint8Array(a*b);
  for(let x=0;x<16;x++)cells[evalAt(U.basis,x)*b+evalAt(V.basis,x)]++;
  const uniform=cells.every(t=>t*a*b===16);
  check(uniform===((U.set&V.set)===1),"private evaluation independence");
  if(uniform)independent++;
  tested++;
}
for(const U of S)for(let l=1;l<16;l++)if(U.set&(1<<l)){
  const images=new Set();
  for(let x=0;x<16;x++)if(!(pop(l&x)&1))images.add(evalAt(U.basis,x));
  check(2*images.size===1<<U.basis.length,"restriction by a common private probe");
  rankDrops++;
}
const heavy=[7,11,13,14,15];
let rectangles=0,tight=0;
for(const A of heavy)for(const B of heavy)for(const C of heavy)for(const D of heavy)
 for(let p=0;p<4;p++)for(let q=0;q<4;q++){
  let h=0,first=0,second=0;
  for(let x=0;x<4;x++){
    first+=((A>>x)&1)&((B>>(x^p))&1);
    second+=((C>>x)&1)&((D>>(x^q))&1);
    for(let y=0;y<4;y++)
      h+=((A>>x)&1)&((B>>(x^p))&1)&((C>>y)&1)&((D>>(y^q))&1);
  }
  check(h===first*second,"independent simultaneous acceptance");
  const lb=(pop(A)+pop(B)-4)*(pop(C)+pop(D)-4);
  check(h>=lb&&lb>0,"two intersections above half");
  if(h===lb)tight++;
  rectangles++;
 }
const overlapping=[7,11,13,14];
check(overlapping.every(x=>pop(x)===3)&&overlapping.reduce((a,b)=>a&b)===0,
      "overlapping private probes can preclude simultaneous acceptance");

const ranges=new Uint32Array(1<<16),injective=new Uint32Array(1<<16);
const uniformPair=new Uint32Array(16*16);
let maps=0,fullRank=0;
for(let x=0;x<16;x++)for(let a=0;a<16;a++)for(let b=0;b<16;b++)for(let c=0;c<16;c++){
  let mask=0;
  for(let t=0;t<8;t++)mask|=1<<(x^((t&1)?a:0)^((t&2)?b:0)^((t&4)?c:0));
  ranges[mask]++;maps++;uniformPair[x*16+(x^a)]++;
  if(pop(mask)===8){injective[mask]++;fullRank++;}
}
check(uniformPair.every(x=>x===256),"unconditioned images at two positions");
for(let i=0;i<16;i++)for(let a=0;a<1<<16;a++)if(a&(1<<i)){
  ranges[a]+=ranges[a^(1<<i)];injective[a]+=injective[a^(1<<i)];
}
for(let a=0;a<1<<16;a++){
  const h=pop(a);
  check(ranges[a]*16**4>=h**8,"affine cube density induction");
  check(injective[a]*16**4>=h**8-7*16**7,"flat containment lower bound");
}
console.log(JSON.stringify({privateSubspaces:S.length,orderedPairs:tested,independentPairs:independent,
  commonRankDrops:rankDrops,acceptanceConfigurations:rectangles,tightAcceptanceBounds:tight,
  overlappingThreeQuarterMasks:overlapping,affineMaps:maps,injectiveAffineMaps:fullRank,
  candidateImageSets:ranges.length},null,2));
