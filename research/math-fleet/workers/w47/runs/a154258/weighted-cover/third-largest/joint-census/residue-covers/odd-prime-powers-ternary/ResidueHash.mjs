function residueHashBound(prime, width, bits=22) {
 const p=BigInt(prime), mask=(1<<bits)-1, plow=Number(p&BigInt(mask));
 const F=[0n,1n];for(let k=2;k<6*width;k++)F.push((F[k-1]+F[k-2])%p);
 const mapPhase=(phase,doSquare)=>{
  const freq=new Map;
  for(let i=0;i<width;i++){
   let v=F[phase+6*i];if(doSquare)v=v*v%p;
   freq.set(v,1+(freq.get(v)??0));
  }
  const entries=[...freq.entries()].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);
  return {hi:entries.map(z=>z[0]),lo:Uint32Array.from(entries,z=>Number(z[0]&BigInt(mask))),wt:Uint32Array.from(entries,z=>z[1])};
 };
 const X=Array.from({length:6},(_,i)=>mapPhase(i,false)),Y=Array.from({length:6},(_,i)=>mapPhase(i,true));
 const seeds=[[[0,2],[2,0],[0,4],[4,0]],[[2,2],[2,4],[4,2],[4,4]]];
 return seeds.map(grid=>{
  const buckets=new Uint32Array(p<=BigInt(mask+1)?Number(p):mask+1);let total=0,cap=0;
  for(let u=0;u<2;u++)for(let v=0;v<2;v++)for(const [a,b] of grid){
   const xs=X[(a+3*u)%6],ys=Y[(b+3*v)%6];let split=ys.hi.length;
   for(let i=0;i<xs.hi.length;i++){
    const x=xs.hi[i],low=xs.lo[i],w=xs.wt[i];
    while(split>0 && x+ys.hi[split-1]>=p)split--;
    for(let j=0;j<split;j++){const n=w*ys.wt[j],h=(low+ys.lo[j])&mask,k=(buckets[h]+=n);if(k>cap)cap=k;total+=n;}
    for(let j=split;j<ys.hi.length;j++){const n=w*ys.wt[j],h=(low+ys.lo[j]-plow)&mask,k=(buckets[h]+=n);if(k>cap)cap=k;total+=n;}
   }
  }
  if(total!==16*width*width)throw Error('lost an index pair');
  return cap;
 });
}
export {residueHashBound};
