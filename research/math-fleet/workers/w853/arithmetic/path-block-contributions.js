"use strict";

// Compute contributions grouped by number of blocks in the marked-gap formula.
function markedGapContributions(n) {
  if (!Number.isInteger(n)||n<2||n>17) throw Error("subset size must be 2 through 17");
  const size=1<<n,all=size-1,card=new Uint8Array(size),q=Array(size).fill(0n);
  const occurrences=Array(size);
  for(let mask=1;mask<size;++mask) {
    card[mask]=1+card[mask&(mask-1)];
    if (card[mask]<2) continue;
    const sites=Array.from({length:n},(_,i)=>i).filter(i=>(mask>>i)&1);
    const span=sites.at(-1)-sites[0],gaps=Array(n).fill(0);
    let weight=BigInt(span)*(1n<<BigInt(sites.length-2));
    ++gaps[span];
    for (let i=1;i<sites.length;++i) {
      const length=sites[i]-sites[i-1];++gaps[length];weight*=BigInt(length);
    }
    q[mask]=weight; occurrences[mask]=gaps;
  }
  const maxBlocks=n>>1;
  const value=Array.from({length:maxBlocks+1},()=>Array(size).fill(0n));
  value[0][0]=1n;
  for(let mask=1;mask<size;++mask) {
    // The least site belongs to exactly one block in an unordered partition.
    for(let part=mask;part;part=(part-1)&mask) {
      if(!q[part] || !(part&(mask&-mask))) continue;
      for(let b=1;2*b<=card[mask];++b) value[b][mask]+=q[part]*value[b-1][mask^part];
    }
  }
  const output=[]; let factorial=1n;
  for(let b=1;b<=maxBlocks;++b) {
    factorial*=BigInt(b);
    const twiceBandCofactor=Array(n).fill(0n);
    for(let part=1;part<size;++part) {
      const mass=q[part]*value[b-1][all^part];
      if(!mass) continue;
      for(let d=1;d<n;++d) if(occurrences[part][d])
        twiceBandCofactor[d]+=mass*BigInt(occurrences[part][d])/BigInt(d);
    }
    output.push({blocks:b,permanentContribution:String(factorial*value[b][all]),
      twiceBandCofactors:twiceBandCofactor.slice(1).map(x=>String(factorial*x))});
  }
  return {n,byBlockCount:output};
}
module.exports={markedGapContributions};
if(require.main===module) console.log(JSON.stringify([8,10,12].map(markedGapContributions),null,2));
