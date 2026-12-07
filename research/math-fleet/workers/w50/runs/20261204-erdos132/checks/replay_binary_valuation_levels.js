const replay = function(){
  let configurations=0,pairs=0,valuationChecks=0,binaryLevels=0,terminalLevels=0,certifiedTwo=0,nonterminalBinary=0,maxBound=0,rareChecks=0,improvement=0,uncovered=0;
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const v2=a=>{if(!a)return Infinity;let k=0;while(a%2===0){k++;a/=2}return k};
  const rem=(a,m)=>((a%m)+m)%m;
  function check(S){
    const n=S.length,counts=new Map(),levels=new Map();
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      const a=S[i][0]-S[j][0],b=S[i][1]-S[j][1],q=a*a-a*b+b*b,k=Math.min(v2(a),v2(b));
      assert(q>0&&Number.isFinite(k)&&v2(q)===2*k,"Eisenstein norm valuation");pairs++;valuationChecks++;
      if(counts.has(q))assert(counts.get(q).k===k,"equal norm grade");
      const entry=counts.get(q)||{k,c:0};entry.c++;counts.set(q,entry);
      const old=levels.get(k)||0;levels.set(k,Math.max(q,old));
    }
    let terminal=Math.max(...levels.keys()),certified=new Set([terminal]),binary=0,coarse=0;terminalLevels++;
    for(const [k,q] of levels){
      const m=2**k,parents=new Map();
      for(const [a,b] of S){
        const parent=[rem(a,m),rem(b,m)].join(","),child=[rem(a,2*m),rem(b,2*m)].join(",");
        if(!parents.has(parent))parents.set(parent,new Set());parents.get(parent).add(child);
      }
      let mass=0;for(const e of counts.values())if(e.k===k)mass+=e.c;
      if(mass<=n)coarse++;
      if([...parents.values()].every(s=>s.size<=2)){
        certified.add(k);binary++;binaryLevels++;
        if(k!==terminal)nonterminalBinary++;
        assert(counts.get(q).c<=n,"binary maximum not rare");
      }
    }
    assert(counts.get(levels.get(terminal)).c<=n,"terminal maximum not rare");
    let R=0;for(const e of counts.values())if(e.c<=n)R++;
    assert(R>=certified.size,"certified level count");
    rareChecks+=counts.size;configurations++;
    if(certified.size>=2)certifiedTwo++;else uncovered++;
    if(certified.size>coarse)improvement++;
    maxBound=Math.max(maxBound,certified.size);
  }
  const grid=[];for(let a=0;a<4;a++)for(let b=0;b<4;b++)grid.push([a,b]);
  for(let mask=0;mask<65536;mask++){const S=grid.filter((_,i)=>mask&(1<<i));if(S.length>=5)check(S)}
  let seed=0x14f9b8d7;const random=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
  for(let t=0;t<8000;t++){let n=5+random(20),S=new Map();while(S.size<n){let a=random(65)-32,b=random(65)-32;S.set(a+","+b,[a,b])}check([...S.values()])}
  for(let t=0;t<4000;t++){
    const depth=2+random(5),words=2**depth,dirs=Array.from({length:depth},()=>[[1,0],[0,1],[1,1]][random(3)]),S=new Map();
    let n=5+random(Math.min(36,words*3)-4);
    while(S.size<n){let word=random(words),tip=random(3),a=0,b=0;for(let k=0;k<depth;k++)if(word&(1<<k)){a+=2**k*dirs[k][0];b+=2**k*dirs[k][1]}a+=words*(tip===1?1:0);b+=words*(tip===2?1:0);S.set(a+","+b,[a,b])}
    check([...S.values()]);
  }
  return {ring:"Z[omega], omega^2+omega+1=0, norm a^2-ab+b^2",configurations,pairs,valuationChecks,binaryLevels,terminalLevels,nonterminalBinary,certifiedTwo,uncovered,improvementOverLayerMass:improvement,rareChecks,maxBound,failures:0,scope:"Finite exact replay; no native proof acceptance or unrestricted coverage."};
};
console.log(JSON.stringify(replay(),null,2));
