// Group the catalogue by a compact signature on its 14 most frequent labels.
// A query visits only buckets whose signature is disjoint from the anchor,
// then verifies all three physical mask words. This is an exact prefilter.
export function indexedDisjointQueries(index) {
  const counts=new Uint32Array(96);
  for(let w=0;w<3;w++) for(const value of index.words[w].subarray(0,index.nrows))
    for(let rest=value;rest;rest=(rest^(rest&-rest))>>>0)
      counts[32*w+31-Math.clz32(rest&-rest)]++;
  const labels=Array.from({length:96},(_,i)=>i).sort((a,b)=>counts[b]-counts[a]||a-b).slice(0,14);
  const byteToCode=Array.from({length:12},()=>new Uint16Array(256));
  for(let j=0;j<labels.length;j++) {
    const k=labels[j],byte=byteToCode[k>>3],bit=1<<(k%8);
    for(let b=0;b<256;b++) if(b&bit) byte[b]|=1<<j;
  }
  function part(v,start) {
    return byteToCode[start][v&255] | byteToCode[start+1][(v>>>8)&255] |
      byteToCode[start+2][(v>>>16)&255] | byteToCode[start+3][v>>>24];
  }
  const signature=(a,b,c)=>part(a,0)|part(b,4)|part(c,8);
  const [low,middle,high]=index.words, limit=1<<labels.length;
  const offsets=new Uint32Array(limit+1),codes=new Uint16Array(index.nrows);
  for(let i=0;i<index.nrows;i++) {
    const code=signature(low[i],middle[i],high[i]);
    codes[i]=code;offsets[code+1]++;
  }
  for(let j=1;j<offsets.length;j++)offsets[j]+=offsets[j-1];
  const cursor=offsets.slice(),indices=new Uint32Array(index.nrows);
  for(let i=0;i<index.nrows;i++)indices[cursor[codes[i]]++]=i;
  return hex=>{
    const mask=BigInt("0x"+hex),words=[0,32,64].map(j=>Number(mask>>BigInt(j)&4294967295n));
    const free=(limit-1)^signature(...words),ids=[],byMax=Array(97).fill(0n);
    let inspected=0;
    for(let bucket=free;;bucket=(bucket-1)&free) {
      const start=offsets[bucket],end=offsets[bucket+1];
      inspected+=end-start;
      for(let at=start;at<end;at++) {
        const id=indices[at];
        if((low[id]&words[0])||(middle[id]&words[1])||(high[id]&words[2]))continue;
        ids.push(id);
        const max=high[id]?96-Math.clz32(high[id]):middle[id]?64-Math.clz32(middle[id]):32-Math.clz32(low[id]);
        byMax[max]|=index.value(id);
      }
      if(!bucket)break;
    }
    for(let n=1;n<byMax.length;n++)byMax[n]|=byMax[n-1];
    ids.sort((a,b)=>a-b);
    return {nrows:ids.length, inspected, byMax, words:[low,middle,high].map(w=>Uint32Array.from(ids,i=>w[i])),
      lookup:index.lookup,value:i=>index.value(ids[i])};
  };
}
