// Independently verify all upward-closed local classifications and every physical coverage count.
export function verifySelected(result,tree,positive,cap,buildCuts,bankWords){
  const literals=new Set(positive),family=new Map(),obstructions=[],rows=[];
  let failed=0;
  const observe={begin(){failed=0;},prefix(p,x,y){if(x>=20&&y>=20)failed=p;}};
  const checker=buildCuts(positive,cap,observe),mask=b=>1n<<BigInt(b);
  const lines=[];
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++)lines.push([a,a+d,a+2*d,a+3*d].map(x=>[x,mask(x)]));
  function openWitness(seed,p){
    if(!literals.has(p))throw Error('nonmember witness');
    const word=BigInt(seed)|(BigInt(p)<<45n);
    let banned=0n;
    for(const q of lines){
      let occupied=0,off=-1;
      for(const [j,b] of q)if(word&b)occupied++;else off=j;
      if(occupied===4)throw Error('crossing arithmetic progression');
      if(occupied===3)banned|=mask(off);
    }
    const all=(1n<<45n)-1n, right=(~(banned>>45n))&all;
    const first=cap[Number(right&((1n<<22n)-1n))]+cap[Number(right>>22n)];
    const second=cap[Number(right&((1n<<23n)-1n))]+cap[Number(right>>23n)];
    if(first<20||second<20)throw Error('claimed open deletion is closed');
    return [first,second];
  }
  function bitsOf(w){const bits=[];for(let k=0;k<45;k++)if(Math.floor(w/2**k)%2)bits.push(k);return bits;}
  for(const group of result.results){
    const positions=bitsOf(group.base),n=positions.length,lim=2**n;
    if(n!==16)throw Error('expected a sixteen-site seed');
    const up=new Uint8Array(lim),physical=new Float64Array(lim);
    for(let j=1;j<lim;j++){const b=j&-j;physical[j]=physical[j^b]+2**positions[31-Math.clz32(b)];}
    for(const row of group.minimal){
      if(!family.has(row.seed)){
        if(!checker.excludes(row.seed))throw Error('candidate fails a physical cut');
        const bits=bitsOf(row.seed);
        if(bits.length!==row.weight||bits.length!==row.witness_after_each_deletion.length)throw Error('invalid weight');
        for(let i=0;i<bits.length;i++){
          const [b,p]=row.witness_after_each_deletion[i];
          if(bits[i]!==b)throw Error('missing deletion');
          openWitness(row.seed-2**b,p);
        }
        family.set(row.seed,0);
      }
      const code=positions.reduce((w,b,i)=>w+(Math.floor(row.seed/2**b)%2)*2**i,0);
      if(physical[code]!==row.seed||up[code])throw Error('unrelated or repeated minimum');
      up[code]=1;
    }
    for(let b=1;b<lim;b*=2)for(let a=0;a<lim;a+=2*b)
      for(let j=a;j<a+b;j++)up[j+b]|=up[j];
    let closed=0,maximal=0;
    for(let j=0;j<lim;j++){
      if(up[j]){closed++;continue;}
      let isMax=true;
      for(let b=1;b<lim;b*=2)if(!(j&b)&&!up[j|b]){isMax=false;break;}
      if(!isMax)continue;
      const seed=physical[j];
      if(checker.excludes(seed)||!failed)throw Error('open maximum has no witness');
      const sums=openWitness(seed,failed);obstructions.push([group.base,seed,failed,...sums]);maximal++;
    }
    if(closed!==group.closed_submasks)throw Error('classification mismatch');
    rows.push({base:group.base,subsets:lim,closed,maximal_open:maximal});
  }
  const words=[...family.keys()].sort((a,b)=>a-b),stride=Math.ceil(words.length/32),U=32768;
  const tables=Array.from({length:3},()=>new Uint32Array(U*stride));
  for(let i=0;i<words.length;i++)for(let j=0;j<3;j++){const h=Math.floor(words[i]/2**(15*j))%U;tables[j][h*stride+(i>>>5)]|=1<<(i&31);}
  for(const t of tables)for(let b=1;b<U;b*=2)for(let off=0;off<U;off+=2*b)
    for(let a=off*stride;a<(off+b)*stride;a++)t[a+b*stride]|=t[a];
  let all=0,union=0;const counts=new Uint32Array(words.length);
  function matched(w,record){
    const a=(w%U)*stride,b=(Math.floor(w/U)%U)*stride,c=Math.floor(w/(U*U))*stride;
    let any=false;
    for(let k=0;k<stride;k++){let m=(tables[0][a+k]&tables[1][b+k]&tables[2][c+k])>>>0;
      if(m)any=true;if(!record&&m)return true;
      while(m){const low=m&-m;counts[32*k+31-Math.clz32(low)]++;m=(m^low)>>>0;}}
    return any;
  }
  function visit(id,w){if(!id)return;if(id===1){all++;if(matched(w,true))union++;return;}
    visit(tree.low[id],w);visit(tree.high[id],w+2**tree.level[id]);}
  visit(tree.low.length-1,0);
  if(all!==8281508||union!==result.union_physical_21_left||bankWords.length!==33840||bankWords.some(w=>matched(w,false)))throw Error('word coverage mismatch');
  for(let i=0;i<words.length;i++)if(result.coverage[words[i]]!==counts[i])throw Error('individual coverage mismatch');
  return {groups:rows,subsets_checked:rows.reduce((s,r)=>s+r.subsets,0),unique_minima:family.size,maximal_open_contexts:obstructions.length,
    direct_deletion_witnesses:words.reduce((n,w)=>n+bitsOf(w).length,0),physical_21_left:all,union,bank_intersection:0,obstructions};
}
