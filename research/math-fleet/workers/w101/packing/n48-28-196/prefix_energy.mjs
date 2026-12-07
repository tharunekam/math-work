// Prefix areas of a rectangle are monotone in the starting coordinate.
// For each orientation take the latest admissible start for a lower bound
// and the earliest start for an upper bound. An eight-label table makes
// checking a subset independent of the number of its possible orientations.
export function prefixEnergy(side,labels,lo,hi) {
  const blocks=Math.ceil(labels.length/8), lows=new Map(), highs=new Map();
  const covered=(stop,start,width,height)=>width*Math.min(height,Math.max(0,stop-start));

  function tables(stop,now,low) {
    const cache=low?lows:highs, key=low?stop:stop*(side+1)+now;
    if(cache.has(key))return cache.get(key);
    const slots=new Uint32Array(blocks*256);
    for(let b=0;b<blocks;b++){
      const weights=new Uint32Array(8);
      for(let bit=0;bit<8;bit++) {
        const j=8*b+bit;
        if(j>=labels.length)break;
        const k=labels[j];
        if(low) {
          weights[bit]=Math.min(covered(stop,Math.min(hi[j],side-k-1),k,k+1),
                                covered(stop,Math.min(hi[j],side-k),k+1,k));
        } else {
          const early=Math.max(lo[j],now);
          weights[bit]=Math.max(covered(stop,early,k,k+1),covered(stop,early,k+1,k));
        }
      }
      const offset=256*b;
      for(let m=1;m<256;m++){
        const bit=m&-m;
        slots[offset+m]=slots[offset+(m^bit)]+weights[31-Math.clz32(bit)];
      }
    }
    cache.set(key,slots);
    return slots;
  }
  return (remaining,now,stop,needed)=>{
    const low=tables(stop,now,true),high=tables(stop,now,false);
    let minimum=0,maximum=0,mask=remaining;
    for(let b=0;mask;b++,mask>>=8n){
      const j=256*b+Number(mask&255n);
      minimum+=low[j]; maximum+=high[j];
    }
    return minimum<=needed&&needed<=maximum;
  };
}
