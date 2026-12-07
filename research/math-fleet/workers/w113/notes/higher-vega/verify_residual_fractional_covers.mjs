// Exact replay of a fractional independent-set cover and its dual for every support.
import { readFileSync } from 'node:fs';
const packet=JSON.parse(readFileSync(new URL('residual-fractional-covers.json',import.meta.url)));
function verify(packet){
 const {adjacencyMasks:adj,certificates}=packet,n=16;
 const check=(p,msg)=>{if(!p)throw Error(msg);};
 const vertices=Array.from({length:n},(_,i)=>i),hist={};
 const independent=m=>vertices.every(i=>!(m>>i&1)||!(adj[i]&m));
 check(adj.length===16&&vertices.every(i=>!(adj[i]>>i&1)&&vertices.every(j=>(adj[i]>>j&1)===(adj[j]>>i&1))),'sixteen-site source');
 let maximalSets=0,coverTerms=0,vertexTerms=0;
 for(const {mask,scale,vertexDual,independentCover,numerator,denominator,sets} of certificates){
  const support=vertices.filter(i=>mask>>i&1);
  const y=Array(n).fill(0);
  for(const [i,a] of vertexDual){check(a>0&&Number.isInteger(a)&&!y[i]&&(mask>>i&1),'vertex weight');y[i]=a;}
  let rows=0;
  for(let s=mask;s;s=(s-1)&mask)if(independent(s)&&support.every(i=>(s>>i&1)||(s&adj[i]))){
   check(y.reduce((q,v,i)=>q+v*(s>>i&1),0)<=scale,'dual bound on independent set');rows++;
  }
  check(rows===sets,'maximal independent census');maximalSets+=rows;
  check(independentCover.every(([s,z])=>!(s&~mask)&&independent(s)&&Number.isInteger(z)&&z>0),'cover sets');
  check(support.every(i=>independentCover.reduce((q,[s,z])=>q+z*(s>>i&1),0)>=scale),'every vertex covered');
  const mass=y.reduce((q,x)=>q+x,0);
  check(mass===independentCover.reduce((q,[_,z])=>q+z,0)&&mass*denominator===scale*numerator,'matching exact objectives');
  coverTerms+=independentCover.length;vertexTerms+=vertexDual.length;
  const key=numerator+'/'+denominator;hist[key]=(hist[key]??0)+1;
 }
 return {supports:certificates.length,maximalSets,coverTerms,vertexTerms,values:hist};
}
console.log(JSON.stringify(verify(packet),null,2));
