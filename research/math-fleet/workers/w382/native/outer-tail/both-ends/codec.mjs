/** Each split is its physical site (0..89). 90 denotes containment with a
 * one-byte global winner index. A packing leaf is 100+row count, followed by
 * one byte for the start and one for the positive difference of each row. */
export function encode(pages, winners){
  const bytes=[];
  function put(t){
    if('site' in t){bytes.push(t.site);put(t.omitted);put(t.taken);return;}
    if('word' in t){const i=winners.indexOf(t.word);if(i<0||i>255)throw Error('unknown winner');bytes.push(90,i);return;}
    if(t.pack.length>155)throw Error('packing too large');
    bytes.push(100+t.pack.length);for(const [a,d] of t.pack)bytes.push(a,d);
  }
  for(const rows of pages)for(const r of rows)put(r.tree);
  return Uint8Array.from(bytes);
}

export function decode(bytes,tails,winners){
  let pos=0;
  function read(){if(pos>=bytes.length)throw Error('short certificate');return bytes[pos++];}
  function get(){
    const tag=read();
    if(tag<90)return {site:tag,omitted:get(),taken:get()};
    if(tag===90){const word=winners[read()];if(word===undefined)throw Error('bad winner');return {word};}
    if(tag<100)throw Error('invalid tag');
    return {pack:Array.from({length:tag-100},()=>[read(),read()])};
  }
  const end=(1n<<23n)-1n;
  const pages=tails.map(lo=>tails.map(hi=>({lo,hi,seed:String(BigInt(lo)|(BigInt(hi)<<67n)),
    answers:winners.filter(w=>(BigInt(w)&end)===BigInt(lo)&&(BigInt(w)>>67n)===BigInt(hi)),tree:get()})));
  if(pos!==bytes.length)throw Error('trailing bytes');return pages;
}