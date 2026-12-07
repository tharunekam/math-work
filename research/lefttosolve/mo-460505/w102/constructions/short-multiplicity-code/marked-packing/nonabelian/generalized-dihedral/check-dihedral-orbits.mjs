function census(factors) {
  const rotations=16, degree=32;
  const radices=factors.map((_,j)=>factors.slice(0,j).reduce((a,b)=>a*b,1));
  const multiply=Array.from({length:degree},(_,x)=>Array.from({length:degree},(_,y)=>{
    let out=(x^y)&16;
    for(let i=0;i<factors.length;i++) {
      const n=factors[i], r=radices[i], a=Math.floor((x%16)/r)%n, b=Math.floor((y%16)/r)%n;
      out+=r*((a+(x<16?b:n-b))%n);
    }
    return out;
  }));
  for(let x=0;x<32;x++)for(let y=0;y<32;y++)for(let z=0;z<32;z++) {
    if(multiply[multiply[x][y]][z]!==multiply[x][multiply[y][z]]) throw Error('associativity');
  }
  const key=b=>b.reduce((v,x)=>32*v+x,0), seen=new Set(), all={},linear={}, small=[];
  let freeUsesReflection=false,total=0;
  for(let a=0;a<32;a++)for(let b=a+1;b<32;b++)for(let c=b+1;c<32;c++)for(let d=c+1;d<32;d++){
    total++;const B=[a,b,c,d];if(seen.has(key(B)))continue;
    const orbit=new Map();
    for(const row of multiply) {
      const image=B.map(x=>row[x]).sort((x,y)=>x-y);orbit.set(key(image),image);
    }
    const n=orbit.size;all[n]=(all[n]||0)+1;const pairs=new Set(), adj=new Set();
    for(const [k,V] of orbit) {
      if(seen.has(k))throw Error('overlapping orbits');
      seen.add(k);
      for(let i=0;i<4;i++)for(let j=i+1;j<4;j++) {
        pairs.add(32*V[i]+V[j]);if(!V[i])adj.add(V[j]);
      }
    }
    if(pairs.size!==6*n)continue;
    if(adj.size*16!==pairs.size)throw Error('degree');
    linear[n]=(linear[n]||0)+1;
    if(n===8)small.push([...adj]);
    if(n===32&&[...adj].some(x=>x>=16))freeUsesReflection=true;
  }
  const central=Array.from({length:15},(_,i)=>i+1).filter(x=>multiply[x][x]===0);
  if(total!==35960||seen.size!==total||linear[16]||freeUsesReflection)throw Error('unexpected orbit');
  for(const adj of small)if(!central.some(x=>adj.includes(x))||adj.filter(x=>x>=16).length>2)throw Error('subgroup');
  if(linear[32] ? 2*central.length>=12 : central.length>=9)throw Error('inventory is inconclusive');
  return {rotation_factors:factors,four_subsets:total,all_orbits:all,linear_orbits:linear,nonidentity_central_involutions:central.length,admissible_packing_count:0};
}
function run(){return [[16],[8,2],[4,4],[4,2,2]].map(census);}
console.log(JSON.stringify(run(),null,2));
