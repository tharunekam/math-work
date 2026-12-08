// Intersect three independent fifteen-site containment tables and count on the full physical catalogue.
export function dictionaryCoverage(masks,tree,bank,trackOriginal){
  if(masks.some((w,i)=>!Number.isSafeInteger(w)||w<=0||w>=2**45||(i>0&&masks[i-1]>=w)))throw Error('invalid sorted dictionary');
  const U=32768,stride=Math.ceil(masks.length/32),planes=Array.from({length:3},()=>new Uint32Array(U*stride));
  for(let i=0;i<masks.length;i++)for(let j=0;j<3;j++){
    const k=Math.floor(masks[i]/2**(15*j))%U;planes[j][k*stride+(i>>>5)]|=1<<(i&31);
  }
  for(const t of planes)for(let b=1;b<U;b*=2)for(let start=0;start<U;start+=2*b)
    for(let k=start*stride;k<(start+b)*stride;k++)t[k+b*stride]|=t[k];
  let key=-1,used=0,physical=0,union=0;const active=new Uint32Array(stride),ids=new Uint32Array(stride),counts=new Uint32Array(masks.length);
  function test(w,record){
    const low=w%U,rest=Math.floor(w/U);
    if(rest!==key){key=rest;used=0;const mid=(rest%U)*stride,high=Math.floor(rest/U)*stride;
      for(let i=0;i<stride;i++){const m=planes[1][mid+i]&planes[2][high+i];if(m){ids[used]=i;active[used++]=m;}}}
    const off=low*stride;let found=false;
    for(let j=0;j<used;j++){const i=ids[j];let v=(planes[0][off+i]&active[j])>>>0;
      if(!v)continue;if(!record)return true;found=true;
      while(v){const b=v&-v;counts[32*i+31-Math.clz32(b)]++;v=(v^b)>>>0;}}
    return found;
  }
  function visit(id,w){if(!id)return;if(id===1){physical++;if(test(w,true))union++;return;}
    visit(tree.low[id],w);visit(tree.high[id],w+2**tree.level[id]);}
  visit(tree.low.length-1,0);
  if(physical!==8281508||bank.length!==33840||bank.some(w=>test(w,false)))throw Error('physical or bank verification');
  let seedHits=0,represented=0;
  if(trackOriginal)for(const [w,n] of trackOriginal){if(test(w,false)){seedHits++;represented+=n;}}
  const profile={},top=[];for(let i=0;i<masks.length;i++){const count=counts[i];if(!count)throw Error('empty physical dictionary entry');top.push([masks[i],count]);
    const bits=masks[i].toString(2).replaceAll('0','').length;profile[bits]=(profile[bits]||0)+1;}
  top.sort((a,b)=>b[1]-a[1]||a[0]-b[0]);
  return {physical,union,bank_intersection:0,seed_hits:seedHits,represented_original_words:represented,weights:profile,individual:[...counts],top:top.slice(0,20)};
}