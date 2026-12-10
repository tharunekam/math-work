function smallPrime(config){
 const [ds,levels,X]=config, mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],N=([x,y])=>x*x+y*y,conj=([x,y])=>[x,-y],pow=(a,n)=>{let z=[1n,0n];for(let k=0;k<n;k++)z=mul(z,a);return z},assert=(b,m)=>{if(!b)throw Error(m)},gcd=(a,b)=>b?gcd(b,a%b):a;
 const ps=ds.map(N),A=[];
 for(let x=0;x*x<=X;x++)for(let y=-Math.ceil(Math.sqrt(X));y<=Math.ceil(Math.sqrt(X));y++)if((x>0||y>0)&&x*x+y*y<=X&&ps.every(p=>BigInt(x*x+y*y)%p!==0n))A.push([BigInt(x),BigInt(y)]);
 const words=[];function rec(v){if(v.length===levels.length){words.push(v);return}for(let j=0;j<=levels[v.length];j++)rec(v.concat(j))}rec([]);
 const F=words.map(w=>w.reduce((z,k,j)=>mul(z,mul(pow(ds[j],k),pow(conj(ds[j]),levels[j]-k))),[1n,0n])),C=F.map(g=>A.map(a=>mul(g,a))),all=new Set(),keys=new Set(C.flat().map(a=>a.join(","))),n0=A.length,n=keys.size;assert(n===A.length*words.length&&C.flat().every(a=>!keys.has(a.map(x=>-x).join(","))),"separation");
 const buckets=new Map();let pairs=0,checks=0,G=0n,collisionRows=0,maxFiber=0,largeGapRows=0,mediumGapRows=0,witness=null;
 for(let i=0;i<words.length;i++)for(let j=0;j<words.length;j++){
  const d=words[i].map((x,k)=>x-words[j][k]),gap=d.map(Math.abs),key=gap.join(","),D=d.reduce((z,k,l)=>mul(z,pow(k>0?ds[l]:conj(ds[l]),Math.abs(k))),[1n,0n]),W=N(D),B=buckets.get(key)||{W,labels:new Set(),maxFiber:0,minRow:n0};buckets.set(key,B);
  for(let a=0;a<n0;a++){
   const row=new Map();for(let b=0;b<n0;b++){const [x,y]=C[i][a],[u,v]=C[j][b],L=(x+u)**2n+(y+v)**2n;assert(L>0n,"positive");pairs++;G=gcd(G,L);B.labels.add(L);all.add(L);
    for(let k=0;k<ps.length;k++){const q=ps[k]**BigInt(levels[k]-gap[k]);assert(L%q===0n&&(!gap[k]||L%(q*ps[k])!==0n),"valuation");checks++}
    const list=row.get(L)||[];if(i!==j&&list.length){const b0=list[0],w=mul([A[b][0]-A[b0][0],A[b][1]-A[b0][1]],conj(D));assert(w.every(x=>x%W===0n),"combined modulus")}
    list.push(b);row.set(L,list);
   }
   if(i!==j){
    const f=Math.max(...[...row.values()].map(a=>a.length));B.maxFiber=Math.max(B.maxFiber,f);B.minRow=Math.min(B.minRow,row.size);maxFiber=Math.max(maxFiber,f);if(f>1)collisionRows++;
    if(W>4n*BigInt(X)){largeGapRows++;assert(f===1,"large gap")}
    else if(W>BigInt(X)){mediumGapRows++;assert(f<=2,"medium gap")}
    // The lattice row bound can be tested without square roots by using an integer upper bound.
    const upper=2*(Math.floor(2*Math.sqrt(X/Number(W)))+1);assert(f<=upper,"general row bound");
    if(f>=3&&!witness){const entry=[...row.entries()].find(([l,v])=>v.length===f);witness={words:[words[i],words[j]],W:String(W),pin:A[a].map(String),opposite:entry[1].map(b=>A[b].map(String)),L:String(entry[0])}}
   }
  }
 }
 const gapStats=[...buckets].map(([gap,b])=>({gap,W:String(b.W),K:b.labels.size,maxFiber:b.maxFiber,minRow:b.minRow}));assert(gapStats.reduce((s,b)=>s+b.K,0)===all.size,"disjoint palettes");
 const K0=gapStats[0].K,large=gapStats.filter(b=>BigInt(b.W)>4n*BigInt(X)).length,med=gapStats.filter(b=>BigInt(b.W)>BigInt(X)&&BigInt(b.W)<=4n*BigInt(X)).length,small=gapStats.length-1-large-med,lower=K0+large*n0+med*Math.ceil(n0/2)+small;assert(all.size>=lower,"threshold palette");
 return {ds:ds.map(a=>a.map(String)),levels,X,A:A.map(a=>a.map(String)),n0,n,K:all.size,K0,G:String(G),pairs,checks,collisionRows,maxFiber,largeGapRows,mediumGapRows,lower,gapStats,witness};
}
const configs=()=>[[[[2n,1n]],[4],16],[[[2n,1n]],[4],36],[[[2n,1n]],[3],64],[[[3n,2n]],[3],36],[[[3n,2n]],[3],64],[[[2n,1n],[3n,2n]],[2,2],36],[[[2n,1n],[3n,2n]],[2,2],64]];
console.log(JSON.stringify(configs().map(smallPrime),null,2));
