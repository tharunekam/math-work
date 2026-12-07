export function packGuides(traces,original,guides,codeLengths) {
  const counts = new Map();
  const flags = traces.map(([tag,,,ordinal]) => {
    const guide = guides.get(ordinal) || 0;
    if (guide && (tag < 32 || ordinal < 0)) throw Error('invalid guided expansion');
    const symbol = 64 * guide + tag;
    counts.set(symbol, (counts.get(symbol)||0)+1);
    return symbol;
  });
  const codes = [...codeLengths(counts)].sort(([a,x],[b,y])=>x-y||a-b);
  const bySymbol = new Map(), levels=[];
  const longest = codes[codes.length-1][1];
  let code=0, previous=0;
  codes.forEach(([symbol,width],index) => {
    if(index) code++;
    code *= 2**(width-previous);
    if(width!==previous) levels.push({width,first:code,start:index,end:0});
    levels[levels.length-1].end=(code+1)*2**(longest-width);
    bySymbol.set(symbol,[code,width]);
    previous=width;
  });
  if(code+1!==2**longest || longest>22) throw Error('incomplete prefix tree');
  function out() {
    const bytes=[];
    let cursor=0;
    return {bytes, get size(){return cursor;},add(bit){if(cursor%8===0)bytes.push(0); if(bit)bytes[bytes.length-1]+=2**(cursor%8);cursor++;},number(n,width){for(let k=0;k<width;k++)this.add(Math.floor(n/2**k)%2);}};
  }
  const lessons=out(), book=out(), header=out(), starts=[];
  const valueWidth=Math.max(...codes.map(([n])=>Math.max(1,Math.ceil(Math.log2(n+1)))));
  codes.forEach(([n])=>book.number(n,valueWidth));
  for(let i=0;i<traces.length;i++) {
    const [,escape,payload] = traces[i];
    const stop=i+1<traces.length?traces[i+1][2]:original.instructions.length;
    const [word,width]=bySymbol.get(flags[i]);
    starts.push(lessons.size);
    for(let bit=width-1;bit>=0;bit--)lessons.add(Math.floor(word/2**bit)%2);
    for(let offset=payload+escape;offset<stop;offset++)lessons.number(original.instructions[offset],8);
  }
  starts.push(lessons.size);
  function slice(bytes,offset,width){let n=0;for(let j=0;j<width;j++)n+=((bytes[Math.floor((offset+j)/8)]||0)>>(offset+j)%8&1)*2**j;return n;}
  const positionWidth=Math.ceil(Math.log2(lessons.size+1));
  const unitBits=positionWidth+14+17;
  const hs=[];
  for(let i=0;i<original.units.length/6;i++) {
    const p=slice(original.units,48*i+31,17), shape=slice(original.units,48*i+17,14);
    if(slice(original.units,48*i,17)!==(traces[p]?.[2]??original.instructions.length)) throw Error('bad original header');
    header.number(starts[p],positionWidth);header.number(shape,14);header.number(p,17);
    hs.push([starts[p],shape,p]);
  }
  return {instructions:lessons.bytes,tags:book.bytes,units:header.bytes,levels,longest,valueWidth,positionWidth,unitBits,hs,totalBits:lessons.size,numberSymbols:codes.length,frequency:[...counts],starts};
}

export function verifyGuideWire(p,original,expectedTraces,guides) {
  const slice=(bank,offset,width)=>{let n=0;for(let i=0;i<width;i++)n+=(((bank[(offset+i)>>>3]||0)>>>((offset+i)&7))&1)*2**i;return n;};
  const nibble=0xf7b3d591e6a2c480n;
  const flip=n=>Number((nibble>>BigInt(4*(n&15)))&15n);
  const reverse=n=>(flip(n)<<13)|(flip(n>>>4)<<9)|(flip(n>>>8)<<5)|(flip(n>>>12)<<1)|((n>>>16)&1);
  for(let i=0;i<131072;i++){let x=0;for(let k=0;k<17;k++)x=x*2+((i>>>k)&1);if(x!==reverse(i))throw Error('bit-order inconsistency');}
  let checked=0,payload=0,hints=0;
  for(let u=0;u<original.units.length/6-1;u++){
    const header=(i)=>[slice(p.units,i*51,20),slice(p.units,i*51+20,14),slice(p.units,i*51+34,17)];
    const [start,shape,first]=header(u),[end,,last]=header(u+1);
    if(slice(original.units,u*48+17,14)!==shape||slice(original.units,u*48+31,17)!==first)throw Error('shape directory');
    let offset=start;
    for(let j=first;j<last;j++){
      const [tag,esc,prior,ordinary]=expectedTraces[j];
      const win=reverse(slice(p.instructions,offset,17));
      let lo=0,hi=p.levels.length-1;
      while(lo<hi){const m=(lo+hi)>>>1;if(win<p.levels[m].end)hi=m;else lo=m+1;}
      const level=p.levels[lo], slot=level.start+(win>>>(17-level.width))-level.first;
      const symbol=slice(p.tags,27*slot,27);
      if((symbol&63)!==tag||(symbol>>>6)!==(guides.get(ordinary)||0))throw Error('tag or hint');
      if(symbol>>>6)hints++;
      offset+=level.width;
      const next=expectedTraces[j+1]?.[2]??original.instructions.length;
      for(let pos=prior+esc;pos<next;pos++){if(slice(p.instructions,offset,8)!==original.instructions[pos])throw Error('copy payload');offset+=8;payload++;}
      checked++;
    }
    if(offset!==end)throw Error('target length');
  }
  return {units:original.units.length/6-1,checkedNodes:checked,copyPayloadOctets:payload,guidedExpansions:hints,reversedWindows:131072,logicalBits:p.totalBits,tagSymbols:p.numberSymbols,instructionBytes:p.instructions.length,tagTableBytes:p.tags.length,directoryBytes:p.units.length};
}

export function codeLengths(freq){let nodes=[...freq].map(([symbol,weight])=>({symbol,weight,min:symbol}));while(nodes.length>1){nodes.sort((a,b)=>a.weight-b.weight||a.min-b.min);let a=nodes.shift(),b=nodes.shift();nodes.push({weight:a.weight+b.weight,min:Math.min(a.min,b.min),left:a,right:b})}let widths=new Map;function walk(v,d){if(v.symbol!==undefined)widths.set(v.symbol,d);else{walk(v.left,d+1);walk(v.right,d+1)}}walk(nodes[0],0);return widths}
