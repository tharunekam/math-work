/** Canonical tables for the 22-bit decision. Each nonterminal's two child IDs
precede it. The two antichains retain all maximal no instances and a physical
twenty-site witness for each minimal yes instance. */
export function encodeFootprint(tables,negatives,positive){
  const bytes=[];
  const write=x=>{if(!Number.isSafeInteger(x)||x<0)throw Error('nonnegative integer required');
    while(x>=128){bytes.push(128+x%128);x=Math.floor(x/128);}bytes.push(x);};
  write(22);write(20);
  for(const layer of tables){write(layer.length);for(const [a,b] of layer){write(a);write(b);}}
  write(negatives.length);let previous=0;
  for(const m of negatives){write(m-previous);previous=m;}
  const rows=positive.slice().sort((a,b)=>a[0]-b[0]);write(rows.length);previous=0;
  for(const [mask,word] of rows){write(mask-previous);write(Math.floor(word/2**22));previous=mask;}
  return Uint8Array.from(bytes);
}
export function decodeFootprint(bytes){
  let cursor=0;
  function take(){let n=0,p=1;while(cursor<bytes.length){
    const x=bytes[cursor++];n+=(x&127)*p;if(x<128)return n;p*=128;if(p>2**49)throw Error('invalid ULEB128');
  }throw Error('unexpected end');}
  if(take()!==22||take()!==20)throw Error('incorrect signature');
  const levels=[],nodes=[null,null];
  for(let k=0;k<22;k++){
    const layer=[];for(let n=take();n;n--){const a=take(),b=take();
      if(a===b||Math.max(a,b)>=nodes.length)throw Error('invalid reduced node');
      for(const x of [a,b])if(x>1&&nodes[x][0]>=k)throw Error('cyclic decision table');
      layer.push([a,b]);nodes.push([k,a,b]);}
    levels.push(layer);
  }
  const no=[],yes=[];let m=0;
  for(let n=take();n;n--){m+=take();no.push(m);}
  m=0;for(let n=take();n;n--){m+=take();yes.push([m,m+take()*2**22]);}
  if(cursor!==bytes.length)throw Error('unread package data');
  const accepts=mask=>{let i=nodes.length-1;while(i>1){const [k,l,r]=nodes[i];i=(mask>>>k)&1?r:l;}return i===1;};
  return {levels,no,yes,accepts};
}