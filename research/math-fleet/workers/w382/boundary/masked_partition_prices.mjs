/** Interval partition prices for a 22-bit availability mask followed by 23 unrestricted sites. */
const powers = Array.from({length:46}, (_,i) => 2**i);

export function optimalCover(mask, recover, small, capacities) {
  const word = mask + (2**23-1)*2**22;
  const shifted = Uint32Array.from({length:45}, (_,i) => Math.floor(word / powers[i]));
  const cost = new Uint8Array(46), last = new Uint8Array(46), count = new Uint8Array(46);
  for (let end=1; end<=45; end++) {
    let best=46, fewest=46;
    for (let size=1; size<=end; size++) {
      const start=end-size;
      const price = size<=20 ? small[shifted[start] & (powers[size]-1)] : capacities[size];
      const trial = cost[start]+price, pieces = count[start]+1;
      if (trial < best || (trial===best && pieces<fewest)) {
        best=trial;
        fewest=pieces;
        last[end]=size;
      }
    }
    cost[end]=best;
    count[end]=fewest;
  }
  if (!recover) return cost[45];
  const parts=[];
  for (let end=45; end>0; end-=last[end]) parts.push(last[end]);
  return parts.reverse();
}

/** Split each tiling at the unique tile containing the first unrestricted site.
 * Prefix prices depend only on the available bits before the cut. Beyond the
 * crossing tile, one unrestricted interval costs its known sharp rank.
 */
export function boundaryTariffs(small,rank) {
  const pow=Array.from({length:46},(_,i)=>2**i);
  const prefix=[new Uint8Array(1)],tail=[Uint8Array.of(rank[23])];
  for(let width=1;width<=22;width++){
    const size=pow[width], p=new Uint8Array(size), t=new Uint8Array(size);
    for(let word=0;word<size;word++){
      let price=rank[width];
      for(let k=1;k<=width;k++){
        const left=width-k;
        const cost=k<=20?small[word>>>left]:rank[k];
        const value=prefix[left][word&(pow[left]-1)]+cost;
        if(value<price)price=value;
      }
      p[word]=price;
    }
    const lengthWide=Math.max(1,21-width);
    let long=46;
    for(let h=lengthWide;h<=23;h++)long=Math.min(long,rank[width+h]+rank[23-h]);
    if(width>=20)t.fill(long);
    else for(let word=0;word<size;word++){
      let price=long;
      for(let h=1;h<lengthWide&&h<=23;h++){
        const v=small[word+(pow[h]-1)*size]+rank[23-h];
        if(v<price)price=v;
      }
      t[word]=price;
    }
    prefix.push(p);tail.push(t);
  }
  const prices=new Uint8Array(pow[22]),hist=Array(25).fill(0);
  for(let word=0;word<prices.length;word++){
    let best=rank[45];
    for(let n=0;n<=22;n++){
      const price=prefix[n][word&(pow[n]-1)]+tail[22-n][word>>>n];
      if(price<best)best=price;
    }
    prices[word]=best;hist[best]++;
  }
  const maximal={17:[],18:[],19:[],20:[]};let edges=0;
  for(let word=0;word<prices.length;word++){
    let later=50;const cost=prices[word];
    for(let absent=(prices.length-1)^word;absent;absent&=absent-1){
      const v=prices[word|(absent&-absent)];if(v<cost||v>cost+1)throw Error('nonmonotone price');later=Math.min(later,v);edges++;
    }
    if(cost in maximal&&later>cost)maximal[cost].push(word);
  }
  return {prices,hist,maximal,edges};
}