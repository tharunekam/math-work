'use strict';
const H=require('./three-old-subsets.js'),I=require('./integer-interval.js'),{clique}=require('../five-chord/clique.js');
const norm=(x,y)=>I.plus(I.plus(I.times(x,x),I.times(x,y)),I.times(y,y));
function candidates(z,K){
 const p=H.pins.map(q=>q.map(v=>I.polynomial(v,z.tt))),qs=[],three=I.point(3);
 for(let i=0;i<K.length;i++)for(let j=0;j<K.length;j++)for(let k=0;k<K.length;k++){
   const x=I.minus(K[j],K[i]),y=I.minus(K[k],K[j]);
   const eq=I.minus(norm(x,y),I.times(I.times(three,z.d),I.minus(I.plus(K[i],I.plus(K[j],K[k])),I.times(three,z.d))));
   if(!I.zero(eq))continue;
   const X=I.over(x,three),Y=I.over(y,three);
   if(p.slice(3).some(([a,b])=>{const value=I.over(norm(I.minus(X,a),I.minus(Y,b)),z.d);return !K.some(w=>I.overlap(w,value))}))continue;
   qs.push({X,Y,tuple:[i,j,k]});
 }
 return qs;
}
function edgeDistance(z,a,b){return I.over(norm(I.minus(a.X,b.X),I.minus(a.Y,b.Y)),z.d)}
function cut(z,qs,colors){
 const edge=qs.map((a,i)=>qs.map((b,j)=>i===j?false:colors.some(v=>I.overlap(v,edgeDistance(z,a,b)))));
 return clique(qs.map((_,i)=>i),edge);
}
function complete(z,K){
 const qs=candidates(z,K);
 if(K.length===8)return {start:qs.length,extra:0,maximum:qs.length<=10?qs.length:cut(z,qs,K)};
 if(K.length!==7)throw Error('unexpected palette size');
 const delta=[];
 for(let i=0;i<3;i++)for(let j=0;j<i;j++)for(let a=0;a<7;a++)for(let b=0;b<7;b++)if(a!==b){
   const x=I.over(I.minus(K[a],K[b]),I.minus(z.aa[j],z.aa[i])),off=I.plus(z.d,I.times(x,x));
   if(!I.overlap(I.minus(off,I.times(z.aa[i],x)),K[a]))continue;
   delta.push(I.minus(off,I.times(z.aa[3-i-j],x)));
 }
 let best=0;
 if(qs.length<=10)best=qs.length;
 else{
   const pair=[];for(let i=0;i<qs.length;i++)for(let j=0;j<i;j++)pair.push(edgeDistance(z,qs[i],qs[j]));
   best=cut(z,qs,K);for(const d of pair)best=Math.max(best,cut(z,qs,[...K,d]));
 }
 delta.push(...K); // Eight actual values can occupy the seven fixed components.
 delta.push(z.d); // Possible center with a fresh pin distance.
 for(const y of delta){
   const full=[...K,y],sites=candidates(z,full);
   best=Math.max(best,sites.length<=10?sites.length:cut(z,sites,full));
 }
 return {start:qs.length,extra:delta.length,maximum:best};
}
module.exports={candidates,edgeDistance,cut,complete};
