export function makeRankStream(traces, original, samples, threshold, codeLengths) {
  const selected=new Map(samples.filter(([,prior,words,after])=>prior-after>threshold*Math.max(1,words.length)).map(([n,,words])=>[n,words]));
  const tagCounts=new Map(),rankCounts=new Map();
  function inc(map,value){map.set(value,1+(map.get(value)||0));}
  const symbols=traces.map(([tag,,,ordinal])=>{
    const words=selected.get(ordinal);
    if(words && (ordinal<0||tag<32))throw Error('guide on non-long instruction');
    const symbol=tag+(words?64*(words.length+1):0);
    inc(tagCounts,symbol);
    for(const w of words||[])inc(rankCounts,w);
    return symbol;
  });
  function alphabet(counts){
    const lengths=[...codeLengths(counts)].sort(([a,x],[b,y])=>x-y||a-b);
    const valueBits=Math.max(1,...lengths.map(([a])=>Math.ceil(Math.log2(a+1))));
    const maxWidth=lengths.at(-1)[1],levels=[],syms=[],codes=new Map();
    if(maxWidth>22||valueBits>16)throw Error('unsafe native bitfield');
    let previous=0,value=0;
    for(let i=0;i<lengths.length;i++){
      const [symbol,width]=lengths[i];
      value=(value+(i?1:0))*2**(width-previous);
      if(width!==previous)levels.push({width,start:i,first:value,end:0});
      levels.at(-1).end=(value+1)*2**(maxWidth-width);
      codes.set(symbol,[value,width]);syms.push(symbol);previous=width;
    }
    if(value+1!==2**maxWidth)throw Error('partial codebook');
    return {maxWidth,valueBits,levels,syms,codes};
  }
  function writer(){
    const bytes=[];let pos=0;
    function put(bit){if(!(pos%8))bytes.push(0);if(bit)bytes[bytes.length-1]|=1<<(pos%8);pos++;}
    return {bytes,get pos(){return pos;},small(n,width){for(let k=0;k<width;k++)put((n>>>k)&1);},code(pair){if(!pair)throw Error('missing symbol');const [n,width]=pair;for(let k=width-1;k>=0;k--)put((n>>>k)&1);}};
  }
  const instructions=writer(),book=writer(),header=writer(), tag=alphabet(tagCounts),rank=alphabet(rankCounts);
  for(const a of [tag,rank]){a.bitBase=book.pos;for(const v of a.syms)book.small(v,a.valueBits);}
  const checkpoints=[];
  for(let i=0;i<traces.length;i++){
    const [,skip,begin,ordinal]=traces[i],stop=traces[i+1]?.[2]??original.instructions.length;
    checkpoints.push(instructions.pos);
    instructions.code(tag.codes.get(symbols[i]));
    for(const w of selected.get(ordinal)||[])instructions.code(rank.codes.get(w));
    for(let j=begin+skip;j<stop;j++)instructions.small(original.instructions[j],8);
  }
  checkpoints.push(instructions.pos);
  function field(bytes,offset,width){let n=0;for(let k=0;k<width;k++)n+=(((bytes[(offset+k)>>>3]||0)>>>((offset+k)%8))&1)*2**k;return n;}
  const positionWidth=Math.ceil(Math.log2(instructions.pos+1));
  for(let i=0;i<original.units.length/6;i++){
    const q=field(original.units,48*i+31,17);
    if((traces[q]?.[2]??original.instructions.length)!==field(original.units,48*i,17))throw Error('baseline code position');
    header.small(checkpoints[q],positionWidth);header.small(field(original.units,48*i+17,14),14);header.small(q,17);
  }
  function summary(a){return {maxWidth:a.maxWidth,valueBits:a.valueBits,levels:a.levels,symbols:a.syms.length,bitBase:a.bitBase};}
  return {instructions:instructions.bytes,tags:book.bytes,units:header.bytes,tag:summary(tag),rank:summary(rank),positionWidth,unitWidth:positionWidth+31,logicalBits:instructions.pos};
}
