// Replay with node independent-replay.js orientation-experiment.json
const data=JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'));
console.log(JSON.stringify((function replay(cases){
 const gcd=(x,y)=>{while(y!==0n){const r=x%y;x=y;y=r}return x};
 const out=[];
 for(const c of cases){
  const all=c.blocks.flat(),Q=all.reduce((s,p)=>s*BigInt(p)**2n,1n);
  const opts=c.blocks.map((block,j)=>{
    const t=c.omissions[j],v=[];
    for(let mask=0;mask<(1<<block.length);mask++){
      const ids=block.map((p,i)=>i).filter(i=>(mask>>i)&1);
      if(ids.length!==t)continue;
      for(let orientation=0;orientation<(1<<t);orientation++){
        let choices=ids.map((i,k)=>{
          const p=block[i];let y=1;while(true){let x=Math.sqrt(p-y*y);if(Number.isInteger(x)&&x%2===1){ // first independent even y; real x odd
             return {p:BigInt(p),x:BigInt(x),y:BigInt((orientation>>k)&1?-y:y)};
          }y++}
        });
        v.push({ids,choices})
      }
    }
    // Lexicographic ordering of support and then orientation, independently of original generator.
    v.sort((a,b)=>{for(let k=0;k<a.ids.length;k++)if(a.ids[k]!==b.ids[k])return a.ids[k]-b.ids[k];return 0});
    return v;
  });
  let words=[[]];for(const block of opts)words=words.flatMap(w=>block.map(o=>w.concat([o])));
  function point(w,rot){
   const factors=w.flatMap(o=>o.choices), den=factors.reduce((s,f)=>s*f.p*f.p,1n);
   let X=Q/den,Y=0n;
   for(const {x,y} of factors){const r=X*x-Y*y;Y=X*y+Y*x;X=r}
   let norm=Q*Q/factors.reduce((s,f)=>s*f.p**3n,1n);
   if(rot)[X,Y]=[-Y,X];
   if(X*X+Y*Y!==norm)throw Error("norm");
   return {X,Y,norm};
  }
  function sampled(seed,rot){const idx=Array.from({length:words.length},(_,i)=>i);for(let i=idx.length-1;i>0;i--){seed=Number((BigInt(seed)*1664525n+1013904223n)%4294967296n);const j=seed%(i+1);const t=idx[i];idx[i]=idx[j];idx[j]=t}return idx.slice(0,c.n).map(i=>point(words[i],rot))}
  const A=sampled(109+c.case,false),B=sampled(909+c.case,true),palette=new Map();let g=0n,minPin=c.n;
  for(const a of A){const pin=new Set();for(const b of B){const d=a.norm+b.norm-2n*(a.X*b.X+a.Y*b.Y);if(d<=0n)throw Error("positive");palette.set(d,(palette.get(d)||0)+1);pin.add(d);g=gcd(g,d)}minPin=Math.min(minPin,pin.size)}
  const r={case:c.case,n:c.n,K:palette.size,rawGcd:String(g),minPinned:minPin,mixedPairs:[...palette.values()].reduce((s,x)=>s+x,0)};
  if(r.K!==c.K||r.rawGcd!==c.rawGcd||r.minPinned!==c.minPinned||r.mixedPairs!==c.pairs)throw Error("independent mismatch "+JSON.stringify(r));
  out.push(r)
 }
 return out;
})(data.cases),null,2));
