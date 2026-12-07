/** Exact physical independence numbers for every mask of up to 23 consecutive sites. */
export function physicalCapacities() {
  const size=2**23,capacity=new Uint8Array(size),subsets=new Uint8Array(size);
  for(let mask=1;mask<size;mask++){
    let value=0;
    for(let d=1;3*d<23;d++){
      const starts=mask&(mask>>>d)&(mask>>>(2*d))&(mask>>>(3*d));
      if(!starts)continue;
      const first=starts&-starts;
      value=Math.max(capacity[mask^first],capacity[mask^(first<<d)],
                     capacity[mask^(first<<(2*d))],capacity[mask^(first<<(3*d))]);
      break;
    }
    if(!value){
      value=1+subsets[mask&(mask-1)];
      subsets[mask]=value;
    }
    capacity[mask]=value;
  }
  // Independently maximize the sizes of all free submasks.
  for(let step=1;step<size;step*=2){
    for(let block=0;block<size;block+=2*step){
      for(let x=block+step;x<block+2*step;x++)subsets[x]=Math.max(subsets[x],subsets[x-step]);
    }
  }
  for(let x=0;x<size;x++)if(capacity[x]!==subsets[x])throw Error("Disagreement on physical mask "+x);
  return capacity;
}

export function contiguousBounds(capacity,width,block) {
  if(width<=block)return capacity;
  const values=new Uint8Array(2**width),crop=2**block-1;
  const population=x=>{let total=0;for(;x;x&=x-1)total++;return total;};
  for(let w=0;w<values.length;w++){
    let upper=width-9;
    for(let start=0;start<=width-block;start++){
      const before=w&((1<<start)-1),after=w>>>(start+block);
      upper=Math.min(upper,capacity[(w>>>start)&crop]+population(before)+population(after));
    }
    values[w]=upper;
  }
  return values;
}

export function partitionBounds(capacity,width) {
  const cuts=width===22?[[11,11],[12,10],[10,12],[5,12,5]]:[[11,12],[12,11],[5,12,6],[6,12,5],[8,8,7]];
  const ranks=new Uint8Array(2**width);
  for(let mask=0;mask<ranks.length;mask++){
    let best=width-9;
    for(const layout of cuts){
      let tail=mask,sum=0;
      for(const k of layout){sum+=capacity[tail&((1<<k)-1)];tail>>>=k;}
      best=Math.min(best,sum);
    }
    ranks[mask]=best;
  }
  return ranks;
}

export function parityBits(mask) {
  let x=mask&0x55555555;
  x=(x|(x>>>1))&0x33333333;
  x=(x|(x>>>2))&0x0f0f0f0f;
  x=(x|(x>>>4))&0x00ff00ff;
  return (x|(x>>>8))&65535;
}
