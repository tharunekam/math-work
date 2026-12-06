import fs from 'node:fs';

function pairCandidates(weights,E){
 const W=weights.reduce((a,b)=>a+b),p=weights.map((x,i)=>x>0?i:-1).filter(i=>i>=0),M=1<<p.length,unique=new Map(),Wp=2*W*W;
 for(let m=0;m<M;m++){const x=Array(weights.length).fill(0);let sm=0;for(const [i,v]of p.entries())if(m>>i&1){x[v]=2*weights[v];sm+=x[v]}const r=W-sm;if(r<0)continue;
 for(const [i,v]of p.entries())if(!(m>>i&1)&&r<=2*weights[v]){x[v]=r;const key=x.join();if(!unique.has(key)){const y=weights.map((a,i)=>2*a-x[i]);const q=E.reduce((a,[i,j])=>a+x[i]*x[j],0);if(25*q<=Wp)unique.set(key,{x:x.slice(),y,q})}x[v]=0}}
 return [...unique.values()].sort((a,b)=>a.q-b.q);
}

function rotationPairCover(points,G,candidates,maxDepth){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a), norm=([x,y,d])=>{const g=gcd(gcd(x,y),d);return [x/g,y/g,d/g]};
 const mid=(a,b)=>norm([a[0]*b[2]+a[2]*b[0],a[1]*b[2]+a[2]*b[1],2*a[2]*b[2]]);
 const cache=new Map();
 function draw(p){if(!cache.has(p.join())){const [x,y,d]=p,w=Array(5).fill(x).concat(Array(5).fill(y),[5*(d-x-y)]),W=5*d;
   cache.set(p.join(),{w,W,c:candidates(w,G)}); }return cache.get(p.join())}
 const slack=(a,b,W,U)=>4*W*U-25*G.reduce((s,[i,j])=>s+a.x[i]*b.x[j]+a.x[j]*b.x[i],0);
 function cover(P,depth){
   const D=P.map(draw),order=[0,1,2].sort((i,j)=>D[i].c.length-D[j].c.length);
   const [a,b,c]=order,pa=D[a],pb=D[b],pc=D[c];let best=null;
   for(const left of pa.c){const other=pc.c.filter(u=>slack(left,u,pa.W,pc.W)>=0);if(!other.length)continue;
    for(const right of pb.c)if(slack(left,right,pa.W,pb.W)>=0){const last=other.find(u=>slack(right,u,pb.W,pc.W)>=0);if(last){best=Array(3);best[a]=left;best[b]=right;best[c]=last;break}}if(best)break}
   if(best)return {p:P,halves:best.map(x=>x.x),margins:best.map((x,i)=>best.map((y,j)=>slack(x,y,D[i].W,D[j].W)))};
   if(depth>=maxDepth)return {p:P,unresolved:true};
   const u=mid(P[0],P[1]),v=mid(P[1],P[2]),w=mid(P[2],P[0]);
   return {children:[[P[0],u,w],[u,P[1],v],[w,v,P[2]],[u,v,w]].map(T=>cover(T,depth+1))};
 }return cover(points,0);
}

const original=JSON.parse(fs.readFileSync(new URL('certificate.json',import.meta.url),'utf8'));
const generated=rotationPairCover([[0,0,1],[1,0,1],[0,1,1]],original.edges,pairCandidates,5);
const compress=tree=>tree.children?tree.children.map(compress):{halves:tree.halves};
if(JSON.stringify(compress(generated))!==JSON.stringify(original.tree))throw Error('Reconstructed policy tree differs.');
console.log('Generated every exact triangle policy.');
