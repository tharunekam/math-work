/** Independent verification uses physical bit shifts instead of projected edge propagation. */
export function replay({partitions,lefts,lengths,bytes},cap) {
  if(!partitions.every(p=>p.length&&p.every(n=>Number.isInteger(n)&&n>0&&n<=20)&&p.reduce((a,b)=>a+b,0)===45))
    throw Error('invalid partition');
  if(lefts.length!==lengths.length)throw Error('row framing');
  let cursor=0,nodes=0,leaves=0,maxDepth=0,maxNodes=0,maxUpper=0;
  const leafUpperHistogram={},full=(1n<<45n)-1n;
  function step(on,off,depth){
    if(cursor>=bytes.length)throw Error('truncated');
    nodes++;maxDepth=Math.max(maxDepth,depth);
    const tag=bytes[cursor++];
    if(tag<45){
      const b=1n<<BigInt(45+tag);
      if((on|off)&b)throw Error('repeated split');
      step(on,off|b,depth+1);step(on|b,off,depth+1);return;
    }
    let id=tag-45;
    if(tag===255){if(cursor+2>bytes.length)throw Error('truncated ID');id=bytes[cursor]+256*bytes[cursor+1];cursor+=2;if(id<210)throw Error('noncanonical ID');}
    if(!partitions[id])throw Error('invalid leaf code');
    let denied=off;
    for(let d=1n;d<=29n;d++){
      const l=on<<d,r=on>>d,ll=l<<d,rr=r>>d;
      denied|=(l&ll&(ll<<d))|(l&ll&r)|(l&r&rr)|(r&rr&(rr>>d));
    }
    let mask=Number((~denied>>45n)&full),upper=0;
    for(const w of partitions[id]){upper+=cap[(mask>>>0)&(2**w-1)];mask=Math.floor(mask/2**w);}
    if(upper>19)throw Error('bound '+upper);
    leaves++;maxUpper=Math.max(maxUpper,upper);leafUpperHistogram[upper]=(leafUpperHistogram[upper]||0)+1;
  }
  for(let i=0;i<lefts.length;i++){
    if(!Number.isSafeInteger(lefts[i])||lefts[i]<0||lefts[i]>=2**45||i&&lefts[i]<=lefts[i-1])throw Error('left order');
    const before=cursor,old=nodes;step(BigInt(lefts[i]),0n,0);
    if(cursor-before!==lengths[i])throw Error('wrong row length');
    maxNodes=Math.max(maxNodes,nodes-old);
  }
  if(cursor!==bytes.length)throw Error('trailing data');
  return {roots:lefts.length,bytes:cursor,partitions:partitions.length,nodes,leaves,maxNodes,maxDepth,maxUpper,leafUpperHistogram};
}
