import {searchCompatibleWords} from "./compatible_prefix_cover.mjs";

// The source stream is strictly increasing. Merge the verified extra masks
// into packed columns without constructing a Set or Map of every BigInt.
export function buildWordArchive(bytes,extras,expected) {
  const extra=[...new Set(extras)].sort((a,b)=>a<b?-1:a>b?1:0);
  const capacity=expected+extra.length;
  const words=Array.from({length:4},()=>new Uint32Array(capacity));
  let count=0,sourceRows=0,i=0,current=0n,delta=0n,shift=0n;
  function add(m){
    if(m<=0n||m>>126n)throw Error("invalid board inventory");
    for(let b=0;b<4;b++)words[b][count]=Number((m>>BigInt(32*b))&4294967295n);
    count++;
  }
  for(const byte of bytes){
    delta|=BigInt(byte&127)<<shift;
    if(byte&128){shift+=7n;continue;}
    if(!delta)throw Error("repeated baseline mask");
    current+=delta;delta=shift=0n;sourceRows++;
    while(i<extra.length&&extra[i]<current)add(extra[i++]);
    if(i<extra.length&&extra[i]===current)i++;
    add(current);
  }
  if(shift||sourceRows!==expected)throw Error("invalid baseline stream");
  while(i<extra.length)add(extra[i++]);
  const value=j=>BigInt(words[0][j])|(BigInt(words[1][j])<<32n)|
    (BigInt(words[2][j])<<64n)|(BigInt(words[3][j])<<96n);
  function lowerBound(key){
    const levels=[0,1,2,3].map(b=>Number((key>>BigInt(32*b))&4294967295n));
    let lo=0, hi=count;
    while(lo<hi){
      const mid=(lo+hi)>>>1;
      let order=0;
      for(let b=3;b>=0;b--)if(words[b][mid]!==levels[b]){
        order=words[b][mid]<levels[b]?-1:1;break;
      }
      if(order<0)lo=mid+1;else hi=mid;
    }
    return lo;
  }
  const lookup=m=>{const j=lowerBound(m);return j<count&&value(j)===m?j:undefined;};
  function cover(prefix,probeCount=12,required=null){
    if(!Number.isSafeInteger(prefix)||prefix<1||prefix>126)throw Error("invalid prefix");
    const end=1n<<BigInt(prefix), rows=lowerBound(end);
    let roots=null;
    if(required!==null){
      roots=[];
      for(const m of new Set(required)){
        if(m>=end-1n)continue;
        const id=lookup(m);if(id===undefined)throw Error("unregistered required mask");roots.push(id);
      }
    }
    return searchCompatibleWords(words,rows,prefix,lookup,value,probeCount,roots);
  }
  function columns(prefix){
    if(!Number.isSafeInteger(prefix)||prefix<1||prefix>126)throw Error("invalid prefix");
    return {words,size:lowerBound(1n<<BigInt(prefix)),value};
  }
  return {count,cover,columns};
}
