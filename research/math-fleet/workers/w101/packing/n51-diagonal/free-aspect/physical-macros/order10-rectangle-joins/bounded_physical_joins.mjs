// Construct new domino-square families by gluing positively realized integral domino rectangles.
export function boundedPhysicalDominoJoins(catalogue, primitives, previous, maxScale, sideLimit, cap=250000,retainPartial=false) {
 const donors=[];
 for(const seed of primitives){const maximum=Math.max(...seed.tiles.map(t=>t[0]));
  for(let factor=1;factor*maximum<=maxScale&&Math.max(seed.w,seed.h)*factor<=sideLimit;factor++)
   donors.push({w:seed.w*factor,h:seed.h*factor,tiles:seed.tiles.map(t=>t.map(v=>v*factor))});}
 const prior=[];
 for(const p of previous)for(let factor=1;factor*p.ks.at(-1)<=maxScale;factor++){
  const mask=p.ks.reduce((m,k)=>m|(1n<<BigInt(factor*k-1)),0n);prior.push({mask});}
 const joined=catalogue(maxScale,[],prior,0,cap,{donors,dimensionBound:sideLimit,retainPartial});
 const families=new Map(),gcd=(a,b)=>b?gcd(b,a%b):a;
 for(const z of joined.boards){const d=z.tiles.reduce((u,v)=>gcd(u,v[0]),0),ks=z.tiles.map(t=>t[0]/d).sort((a,b)=>a-b);
  if(z.side%d||z.tiles.some(t=>t.some(v=>v%d))) throw Error('nonintegral primitive board');
  if(!families.has(ks.join(','))) families.set(ks.join(','),{ks,side:z.side/d,tiles:z.tiles.map(t=>t.map(a=>a/d)),sourceSide:z.side,dilate:d});}
 return {maxScale,sideLimit,partial:!!joined.partial,counts:joined.counts,primitiveRectangles:primitives.length,scaledDonors:donors.length,
  recovered:joined.oldRecovered,newRaw:joined.boards.length,results:[...families.values()]};
}
