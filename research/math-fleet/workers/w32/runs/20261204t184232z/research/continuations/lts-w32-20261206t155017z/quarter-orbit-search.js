function quarterOrbitExperiment(){
 const blocksList=[[[5,13,17],[29,37,41]],[[5,13,17,29],[37,41,53,61]],[[5,13,17],[101,109,113]]];
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const out=[];
 for(let blocks of blocksList)for(let R of [64,96]){
  let V=[];for(let x=1;x<=R;x++)for(let y=0;y<=R;y++)if(x*x+y*y<=R*R)V.push([x,y,x*x+y*y]);
  const admissible=Uint8Array.from({length:4*R*R+1},(_,d)=>+(d>0&&blocks.every(P=>P.some(p=>d%p===0))));
  const E=V.map(()=>new Map());let edgeCount=0,checks=0;
  for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++){
   const [x,y,s]=V[i],[u,v,t]=V[j];let m=s+t,a=2*(x*u+y*v),b=2*(x*v-y*u);checks++;
   if(admissible[m-a]&&admissible[m+a]&&admissible[m-b]&&admissible[m+b]){let d=[...new Set([m-a,m+a,m-b,m+b])];E[i].set(j,d);E[j].set(i,d);edgeCount++}
  }
  const wedges=new Map();
  for(let i=0;i<V.length;i++){let N=[...E[i].keys()].sort((a,b)=>a-b);for(let a=0;a<N.length;a++)for(let b=a+1;b<N.length;b++){let key=N[a]*V.length+N[b];if(!wedges.has(key))wedges.set(key,[]);wedges.get(key).push(i)}}
  const differentDirections=(i,j)=>{let [x,y]=V[i],[u,v]=V[j];return x*v-y*u!==0&&x*u+y*v!==0};
  let hist={},genericHist={},primitive=0,generic=0,total=0,best=null,bestGeneric=null;
  for(let [key,N] of wedges){let i=Math.floor(key/V.length),j=key%V.length;for(let a=0;a<N.length;a++)for(let b=a+1;b<N.length;b++){
   let k=N[a],l=N[b];if(i>=k)continue;total++;
   let D=[...new Set([...E[i].get(k),...E[i].get(l),...E[j].get(k),...E[j].get(l)])].sort((a,b)=>a-b);
   if(D.reduce(gcd,0)!==1)continue;primitive++;hist[D.length]=(hist[D.length]||0)+1;
   let height=Math.max(V[i][2],V[j][2],V[k][2],V[l][2]);let candidate={A:[V[i].slice(0,2),V[j].slice(0,2)],B:[V[k].slice(0,2),V[l].slice(0,2)],D,height};
   function better(old){return !old||D.length<old.D.length||(D.length===old.D.length&&height<old.height)}
   if(better(best))best=candidate;
   if(differentDirections(i,j)&&differentDirections(k,l)){generic++;genericHist[D.length]=(genericHist[D.length]||0)+1;if(better(bestGeneric))bestGeneric=candidate}
  }}
  let audit=[];for(let [label,w] of [["best",best],["bestGeneric",bestGeneric]])if(w){
   let expand=P=>P.flatMap(([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]]).map(p=>p.map(BigInt));let A=expand(w.A),B=expand(w.B),h=new Map();
   if(new Set(A.concat(B).map(x=>x.join(","))).size!==16)throw Error("disjointness");
   for(let [a,b] of A)for(let [c,d] of B){let z=a-c,t=b-d,N=z*z+t*t;for(let P of blocks){if(!P.some(p=>{let r=0n;while((r*r+1n)%BigInt(p)!==0n)r++;return (z+r*t)%BigInt(p)===0n||(z-r*t)%BigInt(p)===0n}))throw Error("coverage")};h.set(N,(h.get(N)||0)+1)}
   let D=[...h.keys()].map(Number).sort((a,b)=>a-b);if(JSON.stringify(D)!==JSON.stringify(w.D)||D.reduce(gcd,0)!==1)throw Error("palette");
   audit.push({label,A:A.map(p=>p.map(Number)),B:B.map(p=>p.map(Number)),histogram:[...h].map(([d,c])=>[Number(d),c]).sort((a,b)=>a[0]-b[0])})
  }
  out.push({blocks,R,vertices:V.length,checks,edgeCount,wedges:wedges.size,total,primitive,generic,hist,genericHist,best,bestGeneric,audit})
 }
 return out;
}
console.log(JSON.stringify(quarterOrbitExperiment(),null,2));
