// Specialize the existing indexed 4-column search to two machine words.
// The row order, MRV samples, singleton shortcut and second-board constraint
// match prefix_cover_indexed_js.mjs. This avoids repeated BigInt operations
// for hundreds of millions of candidate membership checks.
export function coverPrefix64(input,n){
  if(!Number.isSafeInteger(n)||n<1||n>64)throw Error("prefix must be in 1..64");
  const target=(1n<<BigInt(n))-1n, masks=[...new Set(input)].filter(m=>m>0n&&m<=target);
  const lo=new Uint32Array(masks.length),hi=new Uint32Array(masks.length);
  const known=new Map(), col=Array.from({length:n},()=>[]);
  function index(map,l,h,id){
    if(!map.has(h))map.set(h,new Map());
    map.get(h).set(l,id);
  }
  for(let i=0;i<masks.length;i++){
    const m=masks[i];lo[i]=Number(m&4294967295n);hi[i]=Number(m>>32n);
    index(known,lo[i],hi[i],i);
    for(const [offset,part] of [[0,lo[i]],[32,hi[i]]]){
      for(let q=part;q;q=(q^(q&-q))>>>0){const j=31-Math.clz32(q&-q);col[offset+j].push(i);}
    }
  }
  const rank=Array.from({length:n},(_,j)=>j).sort((a,b)=>col[a].length-col[b].length);
  const allLo=Number(target&4294967295n),allHi=Number(target>>32n);
  const failed=new Map(),trail=[];
  let nodes=0,checks=0,memoSize=0;
  function reject(l,h){index(failed,l,h,true);memoSize++;return false;}
  function solve(l,h,root){
    nodes++;
    if(!l&&!h)return true;
    const single=known.get(h)?.get(l);
    if(!root&&single!==undefined){trail.push(single);return true;}
    if(failed.get(h)?.has(l))return false;
    const blockedLo=allLo^l, blockedHi=allHi^h;
    let best=null,examined=0;
    for(const j of rank){
      if(!((j<32?l:h)&(1<<(j%32))))continue;
      const available=[];
      for(const i of col[j]){
        checks++;
        if((lo[i]&blockedLo)||(hi[i]&blockedHi)||(root&&lo[i]===allLo&&hi[i]===allHi))continue;
        available.push(i);
        if(best&&available.length>=best.length)break;
      }
      if(!available.length)return reject(l,h);
      if(!best||available.length<best.length)best=available;
      if(best.length===1||++examined===4)break;
    }
    for(const i of best){
      trail.push(i);
      if(solve((l^lo[i])>>>0,(h^hi[i])>>>0,false))return true;
      trail.pop();
    }
    return reject(l,h);
  }
  const found=solve(allLo,allHi,true);
  const chosen=trail.map(i=>masks[i]);
  if(found&&(chosen.length<2||chosen.reduce((a,b)=>{if(a&b)throw Error("tile repeats");return a|b;},0n)!==target))
    throw Error("incomplete prefix");
  return {prefix:n,catalogued:masks.length,nodes,checks,memo:memoSize,status:found?"WITNESS":"EXHAUSTED",witness:chosen.map(m=>m.toString(16))};
}
