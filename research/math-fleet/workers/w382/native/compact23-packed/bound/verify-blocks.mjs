/** Check word deltas, segment lengths, terminators, and all original packed row bits. */
export function recoverBlocks(blocks,expected) {
  const abc='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_', legacy='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
  let index=0,used=0;
  for(const b of blocks){
    const values=[...b.data].map(c=>abc.indexOf(c));if(values.some(v=>v<0))throw Error('illegal character');
    let cursor=0;const take=()=>{if(cursor>=b.bits)throw Error('truncated bit stream');const i=cursor++;return values[Math.floor(i/6)]>>(i%6)&1;};
    function field(n){let v=0;for(let i=0;i<n;i++)v+=take()*2**i;return v;}
    function number(max){let sum=0,p=1;for(let i=0;i<max;i++){const u=field(6);sum+=(u%32)*p;if(u<32)return sum;p*=32;}throw Error('invalid varint');}
    let prior=b.first;
    for(let j=0;j<b.rows;j++){
      const word=prior+number(10),len=number(4);prior=word;
      const bytes=Array(Math.ceil(len/8)).fill(0);for(let i=0;i<len;i++)bytes[i>>3]|=take()<<(i%8);
      if(!(bytes[(len-1)>>3]>>((len-1)%8)&1))throw Error('absent row terminator');
      let old='';
      for(let i=0;i<bytes.length;i+=3){const a=(bytes[i]<<16)|((bytes[i+1]||0)<<8)|(bytes[i+2]||0);
        old+=legacy[a>>18]+legacy[(a>>12)&63]+(i+1<bytes.length?legacy[(a>>6)&63]:'=')+(i+2<bytes.length?legacy[a&63]:'=');}
      if(JSON.stringify([word,len,old])!==JSON.stringify(expected[index++]))throw Error('different certificate');
    }
    if(cursor!==b.bits||b.data.length!==Math.ceil(b.bits/6)||b.bits%6&&values.at(-1)>>(b.bits%6))throw Error('incorrect padding');used+=cursor;
  }
  if(index!==expected.length)throw Error('row count mismatch');return {rows:index,bits:used};
}
