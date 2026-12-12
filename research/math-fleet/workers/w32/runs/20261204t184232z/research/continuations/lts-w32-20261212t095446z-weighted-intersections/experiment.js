function experiment(){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],N=([a,b])=>a*a+b*b,sub=([a,b],[c,d])=>[a-c,b-d],key=z=>z.join(","),abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return abs(a)};
 const div=(z,g)=>{const d=N(g),w=mul(z,conj(g));return w[0]%d===0n&&w[1]%d===0n};
 const ps0=[[1,2],[3,2],[1,4],[5,2],[1,6],[5,4],[7,2],[5,6],[3,8],[5,8],[9,4],[1,10],[3,10],[7,8],[11,4],[7,10],[11,6],[13,2],[9,10],[7,12],[1,14]].map(z=>z.map(BigInt));
 const isprime=n=>{for(let i=2n;i*i<=n;i++)if(n%i===0n)return false;return n>1n};
 if(!ps0.every(z=>isprime(N(z)))||new Set(ps0.map(z=>String(N(z)))).size!==ps0.length)throw Error("prime list");
 let rows=[];
 for(const h of [8,12,16,21])for(const H of [4,8,16])for(const k of [4,12]){
  const ps=ps0.slice(0,h),pp=ps.map(N),Q=pp.reduce((a,b)=>a*b,1n),full=(1<<h)-1;
  const fact=(t,j)=>(t>>j)&1?conj(ps[j]):ps[j];
  const alpha=t=>ps.reduce((a,_,j)=>mul(a,fact(t,j)),[1n,0n]);
  const prod=t=>pp.reduce((a,p,j)=>((t>>j)&1)?a*p:a,1n);
  const tags=[];
  for(let j=0;j<H/2;j++){const t=(((j+1)*2654435761>>>0)&(full>>>2))*4+2;tags.push(t,full^t)}
  if(new Set(tags).size!==H)throw Error("tags");
  const make=control=>{
   const A=[{t:0,b:[1n,0n]},{t:full,b:[1n,0n]}];
   for(const t of tags){
    const g=mul(conj(fact(t,0)),conj(fact(t,1)));
    const candidates=[];
    for(let x=-25;x<=25;x++)for(let y=-25;y<=25;y++){const z=[BigInt(2*x+1),BigInt(2*y)];if(div(z,g))candidates.push(z)}
    candidates.sort((z,w)=>Number(N(z)-N(w))||Number(z[0]-w[0])||Number(z[1]-w[1]));
    if(candidates.length<k)throw Error("quota");
    for(const z of candidates.slice(0,k))A.push({t,b:control?conj(z):z});
   }
   for(const a of A)a.z=mul(alpha(a.t),a.b);
   const B=A.map(a=>({t:a.t,b:mul([0n,1n],a.b),z:mul([0n,1n],a.z)}));
   if(new Set(A.map(a=>key(a.z))).size!==A.length||new Set(B.map(a=>key(a.z))).size!==B.length||A.some(a=>a.z[0]%2n===0n||a.z[1]%2n!==0n)||B.some(a=>a.z[0]%2n!==0n||a.z[1]%2n===0n))throw Error("distinct/disjoint");
   const R2=A.reduce((m,a)=>N(a.b)>m?N(a.b):m,0n);
   const palette=new Set();let g=0n,edge=0,allPairChecks=0,farPairChecks=0,tripleChecks=0,farCounts=[],maxFar=[],erased=[0,0],maxFiber=0,primitiveChecks=0;
   for(let i=0;i<A.length;i++){
    const a=A[i],active=ps.reduce((m,_,j)=>div(a.b,conj(fact(a.t,j)))?m:m|(1<<j),0),P=prod(active),bound=4n*R2*(Q/P),fib=new Map(),far=new Map();
    for(let j=0;j<B.length;j++){
     const b=B[j],d=N(sub(a.z,b.z)),ds=String(d);palette.add(ds);g=gcd(g,d);edge++;
     if(d===0n)throw Error("zero");
     const D=(a.t^b.t)&active;
     if(i<2&&j>=2&&[0,1].some(l=>((D>>l)&1)&&div(b.b,fact(a.t,l))))erased[i]++;
     if(!fib.has(ds))fib.set(ds,[]);fib.get(ds).push({j,D});
     if(prod(D)**2n>=P){if(!far.has(ds))far.set(ds,[]);far.get(ds).push({j,D});}
    }
    for(const f of fib.values()){
     maxFiber=Math.max(maxFiber,f.length);
     for(let s=0;s<f.length;s++)for(let t=s+1;t<f.length;t++){
      const u=f[s],v=f[t],E=prod(u.D&v.D),nd=N(sub(B[u.j].z,B[v.j].z));
      if(nd%(P*E)!==0n||nd<P*E||E>bound)throw Error("ideal/intersection");
      allPairChecks++;
     }
    }
    let mf=0,fc=0;
    for(const f of far.values()){
     mf=Math.max(mf,f.length);fc+=f.length;
     for(let s=0;s<f.length;s++)for(let t=s+1;t<f.length;t++){
      farPairChecks++;
      for(let u=t+1;u<f.length;u++){
       const E=prod(f[s].D&f[t].D)*prod(f[s].D&f[u].D)*prod(f[t].D&f[u].D);
       if(E*E<P)throw Error("triple");
       tripleChecks++;
      }
     }
    }
    if(P>bound**6n&&mf>2)throw Error("triple capacity");
    if(i<2){farCounts.push(fc);maxFar.push(mf);}
   }
   if(farCounts[0]+farCounts[1]<A.length)throw Error("complement coverage");
   if(Q>(4n*R2)**6n&&2*palette.size<Math.max(...farCounts))throw Error("palette bound");
   if(g!==2n)throw Error("primitive");
   if(!control&&erased.some(x=>x!==A.length-2))throw Error("forced erasure");
   return {n:A.length,K:palette.size,R2:String(R2),Q:String(Q),g:String(g),subperiod:R2<Q,strictTriple:Q>(4n*R2)**6n,edge,allPairChecks,farPairChecks,tripleChecks,farCounts,maxFar,erased,maxFiber};
  };
  const constructed=make(false),control=make(true);
  if(constructed.n!==control.n||constructed.R2!==control.R2)throw Error("matched");
  rows.push({h,H,k,constructed,control});
 }
 return rows;
}
console.log(JSON.stringify(experiment(),null,2));
