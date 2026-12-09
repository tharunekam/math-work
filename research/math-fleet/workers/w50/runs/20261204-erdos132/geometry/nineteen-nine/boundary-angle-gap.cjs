'use strict';
function pin(e){return [Math.floor(e/10),e%10];}
function test(adj,sig){
 const n=adj.length,triples=sig?sig.split('/').map(t=>t.split(':').map(Number)):[];
 for(const [x,y,z] of triples){
  const [v,w]=pin(x);
  if(!((adj[v]^adj[w])&~((1<<v)|(1<<w))))continue;
  const ys=pin(y),zs=pin(z),b=ys.find(t=>zs.includes(t));
  if(b===undefined)continue;
  const a=ys.find(t=>t!==b),c=zs.find(t=>t!==b);
  if([a,c].includes((b+1)%n)&&[a,c].includes((b+n-1)%n))return true;
 }
 return false;
}
module.exports={test};
