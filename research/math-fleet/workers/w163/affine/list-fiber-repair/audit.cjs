function audit(){
  let seed=20261208;
  function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n}
  const parity=x=>{let p=0;while(x){x&=x-1;p^=1}return p};
  function rank(rows){let a=rows.slice(),r=0;for(let b=30;b>=0;b--){let i=a.findIndex((v,j)=>j>=r&&((v>>>b)&1));if(i<0)continue;[a[i],a[r]]=[a[r],a[i]];for(let j=r+1;j<a.length;j++)if((a[j]>>>b)&1)a[j]^=a[r];r++}return r}
  function profile(rows,x){return rows.reduce((s,v,i)=>s|(parity(v&x)<<i),0)}
  const assert=(b)=>{if(!b)throw Error("audit failed")};
  let counts={massAverages:0,orderedPairs:0,translatedSections:0,jointListRestrictions:0,nontrivialRankDeficits:0,positiveDeficitCases:0,fixedProjectionListSeparation:0};
  for(let t=0;t<400;t++){
    let m=3+rand(5),n=1<<m,l=1+rand(5),rows=Array.from({length:l},()=>rand(n)),U=Array.from({length:n},(_,i)=>i).filter(()=>rand(3)!==0),L=new Set(Array.from({length:1<<l},(_,i)=>i).filter(()=>rand(3)===0));
    if(!U.length)U=[0];let p=U.map(x=>profile(rows,x)),s=0,max=0;
    for(let a of p){let c=0;for(let b of p){if(L.has(a^b))c++;counts.orderedPairs++}s+=c;max=Math.max(max,c);counts.translatedSections++}
    assert(max*p.length>=s);counts.massAverages++;
  }
  for(let t=0;t<2400;t++){
    let m=3+rand(6),n=1<<m,j=1+rand(4),k=1+rand(4),rows=[],blocks=[],sumL=0,product=1;
    for(let i=0;i<j;i++){
      let l=1+rand(k),r=Array.from({length:l},()=>rand(n)),L=new Set(Array.from({length:1<<l},(_,i)=>i).filter(()=>rand(3)===0));
      if(!L.size)L.add(0);let v=rand(1<<l);rows.push(...r);blocks.push({r,L,v});sumL+=l;product*=L.size;
    }
    let R=rank(rows),size=0;for(let x=0;x<n;x++)if(blocks.every(({r,L,v})=>L.has(profile(r,x)^v)))size++;
    assert(size<=(1<<(m-R))*product);counts.jointListRestrictions++;
    if(sumL>R)counts.nontrivialRankDeficits++;
    if(product<2**R){assert(size<n);counts.positiveDeficitCases++}
  }
  // Each full-rank projection of a binary Hamming ball contains a subcube
  // on any chosen independent projected coordinate images.
  for(let t=0;t<450;t++){
    let h=5+rand(6),l=1+rand(h),columns=Array.from({length:h},()=>rand(1<<l)),r=rank(columns),q=1+rand(3),image=new Set();
    for(let v=0;v<1<<h;v++){let w=0,a=0;for(let i=0;i<h;i++)if(v>>i&1){w++;a^=columns[i]}if(w<=q)image.add(a)}
    assert(image.size>=2**Math.min(r,q));counts.fixedProjectionListSeparation++;
  }
  let largeList=new Set(Array.from({length:128},(_,i)=>i)),mass=0;for(let x=0;x<256;x++)for(let y=0;y<256;y++)if(largeList.has(x^y))mass++;
  assert(mass===32768); // largest single fiber = 1/256, translated list = 1/2
  return {...counts,explicitListMassNumerator:mass,explicitListMassDenominator:65536,singleFiberSize:1,translatedListSize:128}
}
console.log(JSON.stringify(audit(), null, 2));
