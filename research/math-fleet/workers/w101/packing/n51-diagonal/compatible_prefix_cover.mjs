// Enumerate arbitrary partitions from a geometric square archive, sampling
// the four rarest remaining labels to choose a pivot. After the first board,
// pass down only compatible candidates. Root buckets index the low eight bits.
export function compatiblePrefixCover(input,n,probeCount=0) {
  if(!Number.isSafeInteger(n)||n<1||n>126)throw Error("requires 1..126 labels");
  const target=(1n<<BigInt(n))-1n, masks=[...new Set(input)].filter(m=>m>0n&&m<=target);
  const words=Array.from({length:4},()=>new Uint32Array(masks.length));
  const known=new Map();
  for(let i=0;i<masks.length;i++){
    known.set(masks[i],i);
    for(let b=0;b<4;b++)words[b][i]=Number((masks[i]>>BigInt(32*b))&4294967295n);
  }
  return searchCompatibleWords(words,masks.length,n,m=>known.get(m),i=>masks[i],probeCount,null);
}

export function searchCompatibleWords(words,count,n,lookup,value,probeCount=0,required=null){
  const target=(1n<<BigInt(n))-1n, wholeId=lookup(target);
  const freq=new Uint32Array(n), buckets=Array.from({length:256},()=>[]);
  for(let i=0;i<count;i++){
    buckets[words[0][i]&255].push(i);
    for(let b=0;b<4;b++)for(let q=words[b][i];q;q=(q^(q&-q))>>>0)freq[32*b+31-Math.clz32(q&-q)]++;
  }
  const rank=Array.from({length:n},(_,i)=>i).sort((a,b)=>freq[a]-freq[b]);
  const [a,b,c,d]=words, memo=new Set(),trail=[];
  const probes=rank.slice(0,probeCount).map(j=>{
    const rowBits=words[Math.floor(j/32)], bit=1<<(j%32);
    const buckets=Array.from({length:256},()=>[]);
    for(let i=0;i<count;i++)if(rowBits[i]&bit)buckets[a[i]&255].push(i);
    return {j,bit,buckets};
  });
  let tested=0,probeComparisons=0,probeCuts=0;
  function hasSupport(remaining,blocked) {
    for(const p of probes){
      if(!(remaining&(1n<<BigInt(p.j))))continue;
      let found=false;tested++;
      const free=255^(blocked[0]&255);
      for(let z=free;;z=(z-1)&free){
        for(const i of p.buckets[z]){
          probeComparisons++;
          if(!((a[i]&blocked[0])||(b[i]&blocked[1])||(c[i]&blocked[2])||(d[i]&blocked[3]))){
            found=true;break;
          }
        }
        if(found||!z)break;
      }
      if(!found){probeCuts++;return false;}
    }
    return true;
  }
  let nodes=0,comparisons=0;
  function solve(need,available,root) {
    nodes++;
    if(!need)return true;
    const single=root?undefined:lookup(need);
    if(single!==undefined){trail.push(single);return true;}
    if(memo.has(need))return false;
    let best=root&&required!==null?required:null, selected=0;
    if(best===null)for(const j of rank){
      if(!(need&(1n<<BigInt(j))))continue;
      const w=words[Math.floor(j/32)],bit=1<<(j%32),options=[];
      if(root){
        for(let i=0;i<count;i++)if((w[i]&bit)&&i!==wholeId)options.push(i);
      }else {
        for(const i of available)if(w[i]&bit){
          options.push(i);if(best&&options.length>=best.length)break;
        }
      }
      if(!options.length){memo.add(need);return false;}
      if(!best||options.length<best.length)best=options;
      if(best.length===1||++selected===4)break;
    }
    const outside=target^need;
    const blocked=[0,1,2,3].map(w=>Number((outside>>BigInt(32*w))&4294967295n));
    for(const i of best){
      const next=need^value(i);
      if(memo.has(next))continue;
      const last=next?lookup(next):undefined;
      if(!next||last!==undefined){
        trail.push(i);if(next)trail.push(last);return true;
      }
      const lo=a[i],hi=b[i],u=c[i],v=d[i],candidates=[];
      if(probes.length && (root||available.length>4096) && !hasSupport(next,
          [lo|blocked[0],hi|blocked[1],u|blocked[2],v|blocked[3]])){
        memo.add(next);continue;
      }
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
  const found=solve(target,null,true), chosen=trail.map(value);
  if(found&&(chosen.length<2||chosen.reduce((r,m)=>{if(r&m)throw Error("overlap");return r|m;},0n)!==target))
    throw Error("Invalid square partition");
  return {prefix:n,catalogued:count,nodes,comparisons,memo:memo.size,probeComparisons,probeCuts,tested,
    status:found?"WITNESS":"EXHAUSTED",witness:chosen.map(m=>m.toString(16))};
}
