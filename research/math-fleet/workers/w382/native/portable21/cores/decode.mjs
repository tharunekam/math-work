export function decodePopulation(manifest,chunks){
  const n=manifest.masks,low=new Uint32Array(n),high=new Uint16Array(n);
  let ordinal=0,prior=0;
  for(const [q,input] of chunks.entries()){
    const meta=manifest.chunks[q];
    if(input.length!==meta.bytes||ordinal!==meta.first||prior!==meta.prior)throw Error('invalid chunk boundary');
    let gap=0,place=1;
    for(const b of input){
      gap+=(b&127)*place;
      if(b&128){place*=128;continue;}
      if(!Number.isSafeInteger(gap)||gap<1)throw Error('invalid increasing integer');
      prior+=gap;
      low[ordinal]=prior>>>0;high[ordinal]=Math.floor(prior/2**32);ordinal++;
      gap=0;place=1;
    }
    if(place!==1||gap!==0||meta.stop!==ordinal||meta.last!==prior)throw Error('invalid endpoint');
  }
  if(ordinal!==n)throw Error('short input');
  return {low,high};
}