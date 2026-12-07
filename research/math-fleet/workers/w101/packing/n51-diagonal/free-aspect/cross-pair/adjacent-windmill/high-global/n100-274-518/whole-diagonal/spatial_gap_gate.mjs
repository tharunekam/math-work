/** In a fixed horizontal or vertical slab, every free interval uses
 * whole cross sections from unplaced rectangles. Across distinct gaps of
 * the same slab these tile subsets are disjoint, so every union of gaps
 * has an attainable width. A one-dimensional relaxation only. */
function spatialGapGate(side,boxes) {
  const full=(1n<<BigInt(boxes.length))-1n,limit=(1n<<BigInt(side+1))-1n,
    bits=Array.from({length:side+1},(_,i)=>1n<<BigInt(i)),memo=new Map();
  function attainable(mask) {
    if(memo.has(mask))return memo.get(mask);
    let sums=1n;
    for(let i=0;i<boxes.length;i++)if(mask&(1n<<BigInt(i))){
      const r=boxes[i];sums=(sums|(sums<<BigInt(r.w))|(sums<<BigInt(r.h)))&limit;
    }
    if(memo.size<90000)memo.set(mask,sums);return sums;
  }
  return (mask,placed)=>{
    const sums=attainable(mask);
    for(const swap of [false,true]){
      const start=swap?1:2,span=swap?3:4,cross=swap?2:1,length=swap?4:3,levels=new Set([0]);
      const sorted=placed.slice().sort((a,b)=>a[cross]-b[cross]);
      for(const r of placed){levels.add(r[start]);if(r[start]+r[span]<side)levels.add(r[start]+r[span]);}
      for(const y of levels){
        const gaps=[];let x=0;
        for(const r of sorted)if(r[start]<=y&&y<r[start]+r[span]){
          if(r[cross]>x)gaps.push(r[cross]-x);x=r[cross]+r[length];}
        if(x<side)gaps.push(side-x);
        const parts=[0];let total=0;
        for(const g of gaps){total+=g;if(!(sums&bits[g])||!(sums&bits[total]))return false;
          if(gaps.length<=6){const n=parts.length;for(let j=0;j<n;j++){const v=parts[j]+g;
            if(!(sums&bits[v]))return false;parts.push(v);}}}
      }
    }
    return true;
  };
}
export {spatialGapGate};