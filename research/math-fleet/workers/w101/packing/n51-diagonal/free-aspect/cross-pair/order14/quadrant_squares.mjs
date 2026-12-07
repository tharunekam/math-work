// Enumerate squares filled by a single horizontal and vertical cut. Reflections
// and transposition put the cut coordinates in 0<a<=b<=S/2 without losing layouts.
export function quadrantSquares(components,minSide,maxSide,accept) {
  const bins=new Map(),stride=maxSide+1,lo=new Uint32Array(components.length),hi=new Uint32Array(components.length);
  const key=(w,h)=>Math.min(w,h)*stride+Math.max(w,h);
  for(const [i,[w,h,hex]]of components.entries()){
    if(h>maxSide)continue;const m=BigInt("0x"+hex);
    if(m>>64n)throw Error("Expected at most 64 distinct oblong labels");
    lo[i]=Number(m&4294967295n);hi[i]=Number(m>>32n);
    const k=key(w,h);if(!bins.has(k))bins.set(k,[]);bins.get(k).push(i);
  }
  function pairs(A,B) {
    const result=[];
    for(const i of A)for(const j of B){
      if((lo[i]&lo[j])||(hi[i]&hi[j]))continue;
      result.push([i,j,(lo[i]|lo[j])>>>0,(hi[i]|hi[j])>>>0]);
    }
    return result;
  }
  const summary={shapes:0,pair_tests:0,disjoint_pair_pairs:0,combinations:0,valid:0};
  for(let S=minSide+(minSide%2);S<=maxSide;S+=2)for(let a=1;2*a<=S;a++)for(let b=a;2*b<=S;b++){
    const shape=[[a,b],[S-a,b],[a,S-b],[S-a,S-b]],groups=shape.map(([w,h])=>bins.get(key(w,h)));
    if(groups.some(g=>!g))continue;
    summary.shapes++;
    const order=[0,1,2,3].sort((i,j)=>groups[i].length-groups[j].length);
    const [x,y,z,t]=order;
    summary.pair_tests+=groups[x].length*groups[t].length+groups[y].length*groups[z].length;
    const L=pairs(groups[x],groups[t]);if(!L.length)continue;
    const R=pairs(groups[y],groups[z]);if(!R.length)continue;
    summary.disjoint_pair_pairs+=L.length+R.length;
    summary.combinations+=L.length*R.length;
    for(const [i,j,l1,h1]of L)for(const [k,q,l2,h2]of R){
      if((l1&l2)||(h1&h2))continue;
      summary.valid++;const ids=[];ids[x]=i;ids[t]=j;ids[y]=k;ids[z]=q;
      const mask=BigInt((l1|l2)>>>0)|(BigInt((h1|h2)>>>0)<<32n);
      accept(mask,S,a,b,ids);
    }
  }
  return summary;
}
