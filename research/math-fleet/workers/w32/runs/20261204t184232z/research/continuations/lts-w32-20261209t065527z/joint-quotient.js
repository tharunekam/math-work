function joint(input){
 const P=input.primes.map(BigInt),G=input.factors.map(z=>z.map(BigInt)),q=BigInt(input.q);
 const norm=z=>z[0]*z[0]+z[1]*z[1],dist=(a,b)=>norm([a[0]-b[0],a[1]-b[1]]),mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],gcd=(a,b)=>b?gcd(b,a%b):a,key=z=>z.join(",");
 const results=[];
 for(const old of input.results){
  const sides=old.optimized.map(gr=>gr.flatMap(t=>t.pts.map(z=>({z:z.map(BigInt),slots:t.slots,Z:BigInt(t.Z),idx:t.idx,w:t.w}))));
  const n=old.n; if(sides.some(s=>s.length!==n))throw Error("size");
  const jmat=sides[0].map(a=>sides[1].map(b=>gcd(a.Z,b.Z)));
  let R=0n;for(const t of sides.flat())if(norm(t.z)>R)R=norm(t.z);
  const candidates=sides.map((s,side)=>new Map(s.map(t=>{
   let g=[1n,0n];for(let p=0;p<P.length;p++)g=mul(g,t.slots[p]===2?[P[p],0n]:[G[p][0],t.slots[p]===0?G[p][1]:-G[p][1]]);
   let pool=[];for(let u=-6;u<=6;u++)for(let v=-6;v<=6;v++){if(!u&&!v||((u+v)%2+2)%2!==side)continue;let z=mul(g,[BigInt(u),BigInt(v)]);if(norm(z)>R)continue;let exact=true;for(let p=0;p<P.length;p++)if((z[0]%P[p]===0n&&z[1]%P[p]===0n)!==(t.slots[p]===2)){exact=false;break}if(exact)pool.push(z)}
   pool.sort((a,b)=>norm(a)<norm(b)?-1:norm(a)>norm(b)?1:key(a)<key(b)?-1:1);return[t.idx,pool.slice(0,24)]})));
  let freq=new Map(),rows=sides.map(s=>s.map(()=>new Map())),cross=0;
  const editRow=(row,k,J,delta)=>{let c=row.get(k);if(delta===1){if(!c){c=new Map();row.set(k,c)}else if(!c.has(J))cross++;c.set(J,(c.get(J)||0)+1)}else{if(!c||!c.has(J))throw Error("missing");let m=c.get(J)-1;if(m)c.set(J,m);else{if(c.size>1)cross--;c.delete(J);if(!c.size)row.delete(k)}}};
  const edge=(i,j,k,delta)=>{let v=(freq.get(k)||0)+delta;if(v<0)throw Error("negative");if(v)freq.set(k,v);else freq.delete(k);const J=jmat[i][j];editRow(rows[0][i],k,J,delta);editRow(rows[1][j],k,J,delta)};
  const addPoint=(side,i,z,delta)=>{for(let j=0;j<n;j++){let k=dist(z,sides[1-side][j].z);if(!k)throw Error("disjoint");if(side===0)edge(i,j,k,delta);else edge(j,i,k,delta)}};
  for(let i=0;i<n;i++)addPoint(0,i,sides[0][i].z,1);
  const stat=()=>{let g=0n;for(const k of freq.keys())g=gcd(g,k);return{K:freq.size,cross,gcd:String(g),minA:Math.min(...rows[0].map(x=>x.size)),minB:Math.min(...rows[1].map(x=>x.size)),radialNormCap:String(R)}};
  const initial=stat();if(initial.K!==old.final.K||initial.gcd!=="1")throw Error("baseline");
  let attempts=0,accepted=0,strict=0,ties=0,trace=[];
  for(let sweep=0;sweep<2;sweep++)for(let side=0;side<2;side++){
   let occ=new Set(sides[side].map(t=>key(t.z)));
   for(let j=0;j<n;j++){
    const i=(n-1-j+13*sweep+17*side)%n,t=sides[side][i],original=t.z;let best=original,bestK=freq.size,bestC=cross,priorK=bestK;occ.delete(key(original));addPoint(side,i,original,-1);
    const pool=candidates[side].get(t.idx);let examined=0;
    for(let v=0;v<pool.length&&examined<10;v++){
     const z=pool[(v+5*sweep+3*(i%3))%pool.length];if(key(z)===key(original)||occ.has(key(z)))continue;examined++;attempts++;addPoint(side,i,z,1);
     if(freq.size<bestK||freq.size===bestK&&cross>bestC){best=z;bestK=freq.size;bestC=cross}
     addPoint(side,i,z,-1)
    }
    addPoint(side,i,best,1);t.z=best;occ.add(key(best));
    if(freq.size!==bestK||cross!==bestC)throw Error("incremental drift");
    if(key(best)!==key(original)){accepted++;if(bestK<priorK)strict++;else ties++;trace.push([freq.size,cross])}
   }
  }
  const final=stat();if(final.gcd!=="1")throw Error("primitive final");
  const encode=sides.map(s=>s.map(t=>({...t,z:t.z.map(String),Z:String(t.Z)})));
  results.push({n,initial,final,attempts,accepted,strict,ties,trace,coordinates:encode});
 }
 return {kind:"research-only exact BigInt joint quotient point optimization",primes:input.primes,factors:input.factors,q:input.q,results};
}
const fs=require('fs'); console.log(JSON.stringify(joint(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
