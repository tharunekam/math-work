function repeated(){
 const add=(z,w)=>[z[0]+w[0],z[1]+w[1]], mul=(z,w)=>[z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]],bar=z=>[z[0],-z[1]],N=z=>z[0]*z[0]+z[1]*z[1],GCD=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a},assert=(b,s)=>{if(!b)throw Error(s)}, prime=n=>{if(n<2n)return false;for(let d=2n;d*d<=n;d++)if(n%d===0n)return false;return true},bit=(t,i)=>(t>>i)&1,par=t=>{let b=0;while(t){b^=1;t&=t-1}return b};
 const U=[3n,2n],W=[1n,2n],U2=[2n,1n],W2=[2n,3n],bs=[14,24,94,224,264,544,644,864].map(BigInt), base=bs.map(b=>[[1n,b],[(-1n-6n*b)/5n,(2n-13n*b)/5n]]);
 const used=new Set([5n,13n]);for(const [p,v] of base){assert(N(add(mul(U,p),mul(W,v)))===8n*N(p),"P target");assert(N(add(mul(U2,p),mul(W2,v)))===8n*N(v),"V target");assert(N(v)%5n===0n&&N(v)%25n!==0n&&prime(N(p))&&prime(N(v)/5n),"norm seeds");assert(!used.has(N(p))&&!used.has(N(v)/5n),"distinct");used.add(N(p));used.add(N(v)/5n)}
 const out=[];
 for(const L of [4,6,8])for(const control of [false,true]){
  const rows=base.slice(0,L).map(([p,v],i)=>[p,control&&i%2===0?bar(v):v]).concat([[U,W],[U2,W2]]);const seen=new Set(rows.flat().map(N));for(const r of rows.slice(0,L))seen.add(N(r[1])/5n);
  let candidate=1009n;function next(){while(true){let p=candidate;candidate+=4n;if(seen.has(p)||!prime(p))continue;for(let a=1n;a*a<=p;a+=2n)for(let b=2n;a*a+b*b<=p;b+=2n)if(a*a+b*b===p){seen.add(p);return [a,b]}}}
  for(const r of rows)r.push(next());const tail=[next(),next(),next()],Q=rows.flat().concat(tail).reduce((a,z)=>a*N(z),1n);
  function pt(t,a){let z=[1n,0n];for(let i=0;i<rows.length;i++)for(let k=0;k<3;k++){let f=rows[i][k];z=mul(z,k===bit(t,i)?[N(f),0n]:par(a&(k+1))?bar(f):f)}for(let k=0;k<3;k++)z=mul(z,par(a&(k+1))?bar(tail[k]):tail[k]);return z}
  const types=[[],[]];for(let t=0;t<1<<(L+2);t++){const a=par(t&((1<<L)-1)),b=par(t>>L);if(a===b)types[a].push(t)}
  const clouds=types.map(ts=>ts.flatMap(t=>[0,1,2,3].map(a=>pt(t,a)))),n=clouds[0].length,coordinates=clouds.flatMap((zs,c)=>zs.map(z=>{assert(z[0]%2n===0n&&z[1]%2n!==0n,"integral");const s=BigInt(1-2*c);return [s*z[0]/2n,(s*z[1]-1n)/2n].join(",")}));
  assert(clouds[1].length===n&&new Set(coordinates).size===2*n,"balanced distinct");
  const D=(a,b)=>{let d=N(add(a,b));assert(d>0n&&d%4n===0n,"distance");return d/4n},K=new Set(),reverse=Array.from({length:n},()=>new Set());let minA=n,g=0n;
  for(const a of clouds[0]){let pin=new Set();for(let i=0;i<n;i++){let d=D(a,clouds[1][i]);assert(d%65n===0n,"common factor");if(g!==65n)g=GCD(g,d);pin.add(d);reverse[i].add(d);K.add(d)}minA=Math.min(minA,pin.size)}
  const maps=types.map((ts,k)=>new Map(ts.map((t,i)=>[t,clouds[k][4*i]]))),hist=[new Map(),new Map()],all=new Map(),pins=[new Map(),new Map()];let edges=0;const inc=(m,k)=>m.set(k,(m.get(k)||0)+1);
  for(const t of types[0])for(let i=0;i<L;i++)for(let j=0;j<2;j++){let k=L+j;if(bit(t,i)!==bit(t,k))continue;let s=t^(1<<i)^(1<<k),d=D(maps[0].get(t),maps[1].get(s));assert(K.has(d),"attained");inc(hist[j],d);inc(all,d);edges++;
   for(const [c,w] of [[0,t],[1,s]]){if(!pins[c].has(w))pins[c].set(w,new Map());inc(pins[c].get(w),d)}
   if(!control){let f=2n*Q*N(rows[i][j]);for(let h=0;h<rows.length;h++)if(h!==i&&h!==k)f*=N(rows[h][bit(t,h)]);assert(d===f,"selected norm")}
  }
  const overlap=[...hist[0].keys()].filter(d=>hist[1].has(d)).length;let fiberHist={};for(let v of all.values())fiberHist[v]=(fiberHist[v]||0)+1;
  if(!control){assert(all.size===2**L&&[...all.values()].every(v=>v===L),"uniform cross-context fibers");assert(overlap===2**L-2&&edges===L*2**L,"overlap")}
  const maxPins=pins.map(m=>Math.max(...[...m.values()].flatMap(p=>[...p.values()]))),pinMultiplicity=pins.map(m=>[...m.values()].filter(p=>Math.max(...p.values())>=2).length),radius=clouds.flat().reduce((r,z)=>N(z)>r?N(z):r,0n);assert(radius<Q**4n,"subperiod");
  out.push({L,control,n,K:K.size,gcd:String(g),selectedEdges:edges,selectedPalette:all.size,contextPalettes:hist.map(m=>m.size),overlap,selectedHistogram:fiberHist,minA,minB:Math.min(...reverse.map(m=>m.size)),maxPinA:maxPins[0],maxPinB:maxPins[1],pinMultiplicity,rawRadius2:String(radius),Q:String(Q),rows:rows.map(r=>r.map(z=>z.map(String))),tail:tail.map(z=>z.map(String)),completeEdges:n*n})
 }
 return out;
}
console.log(JSON.stringify(repeated(),null,2));
