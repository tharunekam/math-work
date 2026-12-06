// Enumerate arbitrary partitions from a geometric square archive, sampling
// the four rarest remaining labels to choose a pivot. After the first board,
// pass down only compatible candidates. Root buckets index the low eight bits.
export function compatiblePrefixCover(input,n) {
  if(!Number.isSafeInteger(n)||n<1||n>126)throw Error("requires 1..126 labels");
  const target=(1n<<BigInt(n))-1n, masks=[...new Set(input)].filter(m=>m>0n&&m<=target);
  const words=Array.from({length:4},()=>new Uint32Array(masks.length));
  const freq=new Uint32Array(n),known=new Map(),buckets=Array.from({length:256},()=>[]);
  for(let i=0;i<masks.length;i++){
    const m=masks[i];known.set(m,i);buckets[Number(m&255n)].push(i);
    for(let b=0;b<4;b++){
      const w=Number((m>>BigInt(32*b))&4294967295n);words[b][i]=w;
      for(let q=w;q;q=(q^(q&-q))>>>0)freq[32*b+31-Math.clz32(q&-q)]++;
    }
  }
  const rank=Array.from({length:n},(_,i)=>i).sort((a,b)=>freq[a]-freq[b]);
  const [a,b,c,d]=words, memo=new Set(),trail=[];
  let nodes=0,comparisons=0;
  function solve(need,available,root) {
    nodes++;
    if(!need)return true;
    if(!root&&known.has(need)){trail.push(known.get(need));return true;}
    if(memo.has(need))return false;
    let best=null, selected=0;
    for(const j of rank){
      if(!(need&(1n<<BigInt(j))))continue;
      const w=words[Math.floor(j/32)],bit=1<<(j%32),options=[];
      if(root){
        for(let i=0;i<masks.length;i++)if((w[i]&bit)&&masks[i]!==target)options.push(i);
      }else {
        for(const i of available)if(w[i]&bit){
          options.push(i);if(best&&options.length>=best.length)break;
        }
      }
      if(!options.length){memo.add(need);return false;}
      if(!best||options.length<best.length)best=options;
      if(best.length===1||++selected===4)break;
    }
    for(const i of best){
      const next=need^masks[i];
      if(memo.has(next))continue;
      if(!next||known.has(next)){
        trail.push(i);if(next)trail.push(known.get(next));return true;
      }
      const lo=a[i],hi=b[i],u=c[i],v=d[i],candidates=[];
      let aUnion=0,bUnion=0,cUnion=0,dUnion=0;
      function collect(rows){
        comparisons+=rows.length;
        for(const j of rows){
          if((lo&a[j])||(hi&b[j])||(u&c[j])||(v&d[j]))continue;
          candidates.push(j);aUnion|=a[j];bUnion|=b[j];cUnion|=c[j];dUnion|=d[j];
        }
      }
      if(root){
        const free=255^(lo&255);
        for(let s=free;;s=(s-1)&free){collect(buckets[s]);if(!s)break;}
      }else collect(available);
      const possible=BigInt(aUnion>>>0)|(BigInt(bUnion>>>0)<<32n)|
        (BigInt(cUnion>>>0)<<64n)|(BigInt(dUnion>>>0)<<96n);
      if(possible!==next){memo.add(next);continue;}
      trail.push(i);
      if(solve(next,candidates,false))return true;
      trail.pop();
    }
    memo.add(need);return false;
  }
  const found=solve(target,null,true), chosen=trail.map(i=>masks[i]);
  if(found&&(chosen.length<2||chosen.reduce((r,m)=>{if(r&m)throw Error("overlap");return r|m;},0n)!==target))
    throw Error("Invalid square partition");
  return {prefix:n,catalogued:masks.length,nodes,comparisons,memo:memo.size,
    status:found?"WITNESS":"EXHAUSTED",witness:chosen.map(m=>m.toString(16))};
}
