export function maximalPaleyCores() {
  const V=Array.from({length:17},(_,i)=>i),q=new Set([1,2,4,8,9,13,15,16]);
  const red=(v,w)=>q.has((v+17-w)%17);
  function* choose(a,k,start=0,p=[]) {
    if(k===0){yield p;return;}
    for(let i=start;i<=a.length-k;i++)yield* choose(a,k-1,i+1,[...p,a[i]]);
  }
  const old=M=>[...choose(M,3)].every(([a,b,c])=>red(a,b)!==red(a,c)||red(a,c)!==red(b,c));
  const add=(t,x)=>t[x]=(t[x]??0)+1;
  const sizes={},profiles={},maxMultiplicity={},mixed={},histogram={};
  const examples={};let total=0,oldTotal=0;
  for(let size=0;size<=5;size++)for(const M of choose(V,size)){
    if(!old(M))continue;oldTotal++;
    const O=V.filter(v=>!M.includes(v));
    if(O.some(v=>old([...M,v])))continue;
    const masks=O.map(v=>M.reduce((m,x,i)=>m+(red(v,x)?1<<i:0),0));
    const cells=new Map;
    for(let i=0;i<O.length;i++) {
      const vs=cells.get(masks[i])??[];
      vs.push(O[i]);cells.set(masks[i],vs);
    }
    for(const vs of cells.values())if(vs.length>=2){
      const r=red(vs[0],vs[1]);
      if([...choose(vs,2)].some(([x,y])=>red(x,y)!==r))throw Error("nonmonochromatic fiber");
    }
    const max=Math.max(...[...cells.values()].map(z=>z.length));
    const z=masks.filter(x=>x!==0&&x!==(1<<size)-1).length;
    total++;add(sizes,size);add(profiles,cells.size);add(maxMultiplicity,max);add(mixed,z);
    const label=[size,cells.size,max,z].join(",");add(histogram,label);
    if(!Object.hasOwn(examples,label))examples[label]={core:M,outside:O,profiles:masks};
  }
  return {n:17,oldForbidden:3,newForbidden:4,allOldSetsChecked:oldTotal,
    maximalOldCores:total,coreSizes:sizes,occupiedTraces:profiles,
    largestMonochromaticFiber:maxMultiplicity,mixedOutsiders:mixed,
    jointHistogram_size_traces_maximum_mixed:histogram,firstRepresentatives:examples};
}

process.stdout.write(JSON.stringify(maximalPaleyCores(),null,2)+"\n");
