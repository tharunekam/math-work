function anchorExperiment(){
 const mod=(x,p)=>(x%p+p)%p, norm=(x,y)=>x*x-x*y+y*y;
 const root=p=>Array.from({length:p},(_,i)=>i).filter(i=>mod(i*i+i+1,p)===0);
 const generator=p=>{for(let x=0;x<=2*Math.sqrt(p);x++)for(let y=0;y<=2*Math.sqrt(p);y++)if(norm(x,y)===p)return [x,y];throw Error("split generator");};
 const specs=[[[19,31,73],64],[[31,97,193],64],[[19,97,307],64],[[19,31,43,61],128]];
 const result=[];
 for(const [ps,n] of specs){
  const k=ps.length,q=k+4,P=ps.reduce((a,b)=>a*b,1),R2=Math.floor(P/2**(k/2)),M=Math.ceil(2*Math.sqrt(R2/3)),rs=ps.map(root),G=ps.map(generator),anchors=[[0,0],[1,0],...G];
  for(let seed=1;seed<=3;seed++){
   let state=(seed*32719+P)>>>0;
   const rand=m=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return Math.floor(state/4294967296*m);};
   const sets=ps.map((p,j)=>{
    const S0=new Set(anchors.map(([x,y])=>mod(x+rs[j][0]*y,p))),T0=new Set(anchors.map(([x,y])=>mod(x+rs[j][1]*y,p)));
    const S=new Set(S0),T=new Set;
    while(S.size<q)S.add(rand(p));while(T.size<q){const t=rand(p);if(!T0.has(t))T.add(t);}
    return [S,T];
   });
   const pool=[];
   for(let x=-M;x<=M;x++)for(let y=-M;y<=M;y++){
    const L=norm(x,y);if(L>R2)continue;let ok=true;
    for(let j=0;j<k;j++){const p=ps[j],[S,T]=sets[j],u=mod(x+rs[j][0]*y,p),v=mod(x+rs[j][1]*y,p);if(S.has(u)===T.has(v)){ok=false;break}}
    if(ok)pool.push([x,y,L]);
   }
   pool.sort((a,b)=>a[2]-b[2]||a[0]-b[0]||a[1]-b[1]);
   const key=([x,y])=>x+","+y, all=new Set(pool.map(key)), anchorSet=new Set(anchors.map(key));
   if(anchors.some(a=>!all.has(key(a))))throw Error("missing anchor");
   if(pool.length<2*n)throw Error("small pool");
   const A=[[0,0]],B=[[1,0],...G];
   for(const pt of pool){if(anchorSet.has(key(pt)))continue;const t=pt.slice(0,2);if(A.length===n&&B.length===n)break;if(A.length<=B.length&&A.length<n||B.length===n)A.push(t);else B.push(t);}
   if(A.length!==n||B.length!==n||new Set([...A,...B].map(key)).size!==2*n)throw Error("balanced");
   const radiusSq=Math.max(...[...A,...B].map(([x,y])=>norm(x,y)));
   if(radiusSq>R2)throw Error("radius");
   const labels=new Set,counts=Array(1<<k).fill(0);let edges=0;
   for(const a of A)for(const b of B){
    const L=norm(a[0]-b[0],a[1]-b[1]);labels.add(L);let s=0;for(let j=0;j<k;j++)if(L%ps[j]===0)s|=1<<j;counts[s]++;edges++;
   }
   if(!labels.has(1)||ps.some(p=>!labels.has(p)))throw Error("missing actual prime labels");
   // Independent BigInt encoding, including every mixed edge.
   const replay=new Set;
   for(const b of B)for(const a of A){const dx=BigInt(a[0]-b[0]),dy=BigInt(a[1]-b[1]);replay.add(Number(((2n*dx-dy)**2n+3n*dy**2n)/4n));}
   if(replay.size!==labels.size||[...labels].some(L=>!replay.has(L)))throw Error("replay");
   let h=2166136261>>>0;for(const L of [...labels].sort((a,b)=>a-b))h=Math.imul(h^L,16777619)>>>0;
   result.push({ps,k,q,P,n,seed,R2,radiusSq,K:labels.size,pool:pool.length,edges,counts,actualPrimeLabels:[1,...ps],digest:h.toString(16),sets:sets.map(([S,T])=>[[...S].sort((a,b)=>a-b),[...T].sort((a,b)=>a-b)]),A,B});
  }
 }
 return result;
}
console.log(JSON.stringify(anchorExperiment(),null,2));
