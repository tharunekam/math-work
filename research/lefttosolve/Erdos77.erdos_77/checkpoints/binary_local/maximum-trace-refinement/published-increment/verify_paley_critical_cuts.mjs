export function paleyCriticalCuts() {
  const n=17,q=new Set(Array.from({length:8},(_,i)=>(i+1)**2%n));
  const edge=(u,v)=>q.has((u-v+n)%n);
  const vertices=Array.from({length:n},(_,i)=>i);
  function* choices(xs,k,start=0,acc=[]) {
    if(k===0){yield acc;return;}
    for(let j=start;j<=xs.length-k;j++)yield* choices(xs,k-1,j+1,[...acc,xs[j]]);
  }
  const mono=S=>{const color=edge(S[0],S[1]);return S.every((x,i)=>S.slice(i+1).every(y=>edge(x,y)===color));};
  const k4=[...choices(vertices,4)]; if(k4.some(mono))throw Error("ambient K4");
  const tally=(m,k)=>{m[String(k)]=(m[String(k)]??0)+1;};
  const cnt={}, largest={}, mixed={}, shapes={},marked=Array(n).fill(0);let total=0,example;
  for(const M of choices(vertices,5)) {
    if([...choices(M,3)].some(mono))continue;
    total++;M.forEach(v=>marked[v]++);
    const outsider=vertices.filter(v=>!M.includes(v));
    const masks=outsider.map(v=>M.reduce((a,x,j)=>a+(edge(v,x)?1<<j:0),0));
    const cells=new Map;for(const m of masks)cells.set(m,(cells.get(m)??0)+1);
    tally(cnt,cells.size);tally(largest,Math.max(...cells.values()));
    tally(mixed,masks.filter(m=>m!==0&&m!==31).length);
    const shape=[...cells.values()].sort((a,b)=>b-a).join(",");tally(shapes,shape);
    if(!example)example={old:M,outside:outsider,masks};
  }
  const orbit=new Set, stabilizer=[];
  const base=example.old.join(",");
  for(let a=1;a<n;a++)for(let b=0;b<n;b++){
    const image=example.old.map(x=>(a*x+b)%n).sort((x,y)=>x-y);
    if([...choices(image,3)].some(mono))throw Error("affine image is not a critical copy");
    orbit.add(image.join(","));if(image.join(",")===base)stabilizer.push([a,b]);
  }
  if(orbit.size!==total || total!==272 || Object.keys(cnt).join(",")!=="12"
    || Object.keys(largest).join(",")!=="1" || Object.keys(mixed).join(",")!=="11")
    throw Error("critical cuts or affine orbit mismatch");
  return {affineOrbitSize:orbit.size,affineStabilizer:stabilizer,modulus:n,quadraticResidues:[...q].sort((a,b)=>a-b),fourSubsets:k4.length,
    monochromaticFourSubsets:0,fiveSubsets:[...choices(vertices,5)].length,
    inducedTriangleFreeInBothColors:total,copiesThroughVertex:marked,
    occupiedProfiles:cnt,largestProfile:largest,mixedOutsiders:mixed,profileMultiplicities:shapes,example};
}

process.stdout.write(JSON.stringify(paleyCriticalCuts(),null,2)+"\n");
