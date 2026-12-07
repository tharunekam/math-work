'use strict';

function independentTails(ctx,onBoard,geometry={width:90,nearStart:45,farStart:67,fixed:0n}){
  const width=23,full=(1<<width)-1,zeta=new Uint8Array(full+1);
  const groups=Array.from({length:width+1},()=>[]),cache=new Map();
  const ending=Array.from({length:width},(_,i)=>{
    const triples=[];
    for(let d=1;3*d<=i;d++)triples.push((1<<(i-d))|(1<<(i-2*d))|(1<<(i-3*d)));
    return triples;
  });
  function enumerate(i,mask,k){
    if(i===width){groups[k].push(mask);zeta[mask]=k;return;}
    enumerate(i+1,mask,k);
    if(ending[i].every(t=>(mask&t)!==t))enumerate(i+1,mask|(1<<i),k+1);
  }
  enumerate(0,0,0);
  for(let bit=1;bit<=full;bit*=2)for(let block=0;block<=full;block+=2*bit)
    for(let j=block;j<block+bit;j++)if(zeta[j+bit]<zeta[j])zeta[j+bit]=zeta[j];
  for(let m=0;m<=full;m++)if(zeta[m]!==ctx.capacity[m])throw Error('different induced capacity '+m);
  const result={capacityMasks:full+1,physicalBoards:0,positiveBoards:0,maximumFreeOn23:zeta[full]};
  function index(k){
    if(cache.has(k))return cache.get(k);
    const words=groups[k],columns=[];
    for(let bit=0;bit<23;bit++){
      const plane=new Uint32Array(Math.ceil(words.length/32));
      for(let i=0;i<words.length;i++)if(words[i]&(1<<bit))plane[i>>>5]|=1<<(i&31);
      let hex='';for(let i=plane.length-1;i>=0;i--)hex+=plane[i].toString(16).padStart(8,'0');
      columns.push(BigInt('0x'+(hex||'0')));
    }
    const data={words,columns,ones:(1n<<BigInt(words.length))-1n};
    cache.set(k,data);return data;
  }
  function check(word,near,allowed,need){
    const {words,columns,ones}=index(need);
    let active=ones;
    for(let v=full^allowed;v;v&=v-1)active&=~columns[31-Math.clz32(v&-v)];
    const hex=active.toString(16),base=BigInt(word)|(BigInt(near)<<BigInt(geometry.nearStart))|geometry.fixed;
    for(let end=hex.length,offset=0;end>0;end-=8,offset+=32){
      let bits=parseInt(hex.slice(Math.max(0,end-8),end),16)>>>0;
      while(bits){
        const j=offset+31-Math.clz32(bits&-bits);
        bits=(bits&(bits-1))>>>0;
        const board=base|(BigInt(words[j])<<BigInt(geometry.farStart));result.physicalBoards++;
        let progression=false;
        for(let d=1;3*d<geometry.width;d++){const s=BigInt(d);if(board&(board>>s)&(board>>(2n*s))&(board>>(3n*s))){progression=true;break;}}
        if(!progression){result.positiveBoards++;if(!onBoard)throw Error('physical counterexample '+board);onBoard(board);}
      }
    }
  }
  return {result,check};
}
module.exports={independentTails};
