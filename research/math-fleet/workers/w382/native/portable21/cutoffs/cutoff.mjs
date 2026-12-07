/** Evaluate the right sites forbidden by three occupied points in the left half.
Only right offsets 0..21 can be forced in this way. A 22-bit unsigned window at
left offset 45-k equals the possible right endpoints shifted back k places. */
export function crossingMask(low,high){
  function slice(n){
    if(n<0)return low<<(-n);
    if(n===0)return low;
    if(n<32)return (low>>>n)|(high<<(32-n));
    return high>>>(n-32);
  }
  let banned=0;
  for(let d=1;d<=22;d++)banned|=slice(45-d)&slice(45-2*d)&slice(45-3*d);
  return banned&4194303;
}
export function exactSmallCapacity(n){
  const scores=new Uint8Array(2**n);
  for(let w=1;w<scores.length;w++){
    let d=1,hits=0;for(;3*d<n;d++){hits=w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d));if(hits)break;}
    if(!hits){scores[w]=scores[w&(w-1)]+1;continue;}
    const p=hits&-hits;
    scores[w]=Math.max(scores[w^p],scores[w^(p<<d)],scores[w^(p<<(2*d))],scores[w^(p<<(3*d))]);
  }
  return scores;
}
export function cutoffScores(multiplicity,caps,target){
  const small=exactSmallCapacity(22),byCut=Array(23).fill(0),hist=Array(46).fill(0),certified=[];
  for(let banned=0;banned<multiplicity.length;banned++){
    const n=multiplicity[banned];if(!n)continue;
    const allowed=4194303^banned;
    let best=45;
    for(let k=0;k<=22;k++){
      const score=small[allowed & (2**k-1)]+caps[45-k];
      if(score<=target)byCut[k]+=n;
      best=Math.min(best,score);
    }
    hist[best]+=n;
    if(best<=target)certified.push(banned);
  }
  return {byCut,hist,eligible_masks:certified.length,total:hist.slice(0,target+1).reduce((a,b)=>a+b,0)};
}