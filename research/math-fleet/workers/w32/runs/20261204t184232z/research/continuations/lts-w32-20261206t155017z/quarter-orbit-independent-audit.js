const fs=require('node:fs');
function alternateOrbitAudit(input) {
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 let out=[];
 for(let {blocks,R,vertices,checks,edgeCount,total,primitive,generic,hist,genericHist} of input){
  const V=[];for(let x=1;x<=R;x++)for(let y=0;y<=R;y++)if(x*x+y*y<=R*R)V.push([x,y]);
  const P=V.map(([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]]);
  const table=new Uint8Array(4*R*R+1);
  for(let d=1;d<table.length;d++)table[d]=+(blocks.every(B=>B.some(p=>d%p===0)));
  const E=V.map(()=>new Map());let ec=0,pc=0;
  for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++){
   pc++;let [x,y]=V[i],ds=[];for(let [u,v] of P[j]){let d=(x-u)*(x-u)+(y-v)*(y-v);if(!table[d])break;ds.push(d)}
   if(ds.length===4){E[i].set(j,ds);E[j].set(i,ds);ec++}
  }
  let tot=0,pr=0,ge=0,H={},G={};
  let active=V.map((_,i)=>i).filter(i=>E[i].size>=2);
  // Different enumeration: take the smallest vertex i, any larger
  // same-side vertex j, then pairs of common neighbors larger than i.
  const neighbors=E.map(m=>[...m.keys()]);
  for(let a=0;a<active.length;a++)for(let b=a+1;b<active.length;b++){
   let i=active[a],j=active[b];let short=neighbors[i].length<neighbors[j].length?i:j,long=short===i?j:i;
   let N=neighbors[short].filter(k=>k>i&&E[long].has(k));
   if(N.length<2)continue;
   tot+=N.length*(N.length-1)/2;
   // Factor the GCD through the two incident edge spectra per common neighbor.
   let g=N.map(k=>E[i].get(k).concat(E[j].get(k)).reduce(gcd,0));
   const diff=(i,j)=>{let [x,y]=V[i],[u,v]=V[j];return (x*v-y*u)!==0&&(x*u+y*v)!==0};
   for(let c=0;c<N.length;c++)for(let d=c+1;d<N.length;d++){
    if(gcd(g[c],g[d])!==1)continue;
    pr++;let k=N[c],l=N[d],D=new Set(E[i].get(k).concat(E[j].get(k),E[i].get(l),E[j].get(l))),m=D.size;H[m]=(H[m]||0)+1;
    if(diff(i,j)&&diff(k,l)){ge++;G[m]=(G[m]||0)+1}
   }
  }
  if(V.length!==vertices||pc!==checks||ec!==edgeCount||tot!==total||pr!==primitive||ge!==generic||JSON.stringify(H)!==JSON.stringify(hist)||JSON.stringify(G)!==JSON.stringify(genericHist))throw Error("mismatch "+JSON.stringify({blocks,R,ec,pc,tot,pr,ge,H,G}));
  out.push({blocks,R,vertices:V.length,checks:pc,edges:ec,active:active.length,total:tot,primitive:pr,generic:ge,hist:H,genericHist:G});
 }
 return out;
}
console.log(JSON.stringify(alternateOrbitAudit(JSON.parse(fs.readFileSync(__dirname+'/quarter-orbit-results.json','utf8'))),null,2));
