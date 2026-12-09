'use strict';
const {ranks,admitsFour}=require('./eleven-seven-saturated-mirror.cjs');
const {kindFor,projection,eliminates}=require('./eleven-seven-mirror-field.cjs');
const {integerPolynomials}=require('../verify_eight_seven_chords.js');

const Z=integerPolynomials(),c=n=>[BigInt(n)],x=[0n,1n],sk=(a,k)=>a.map(v=>v*BigInt(k)),sq=a=>Z.mul(a,a);
function equalHeights(){
 const A=Z.sub(c(4),sq(x)),B=Z.sub(c(4),sk(sq(x),4)),D=Z.sub(c(4),sq(Z.add(c(1),x))),V=Z.sub(sk(sq(x),4),c(1));
 const num=Z.sub(Z.sub(Z.add(A,D),B),V);
 const full=Z.sub(sq(Z.sub(sq(num),sk(Z.add(Z.mul(B,V),Z.mul(A,D)),4))),sk(Z.mul(Z.mul(B,V),Z.mul(A,D)),64));
 return Z.without(Z.without(full,x),Z.sub(x,c(1)));
}
function finish(data){
 const S=1<<20,results=[];
 for(const row of data){if(!row.open)continue;
  const w=row.word,kind=kindFor(w),P=projection(w),remain=[];
  for(const bounds of row.frontier){
   const a=bounds.slice(0,2),b=bounds.slice(2);
   if(kind===4&&eliminates(equalHeights(),...a,S))continue;
   const q=ranks([...w].map(Number),a,b);if(!q)continue;
   const range=P?.index===0?a:b;
   if(admitsFour(q.p,q.L,(i,j,k)=>!P||!eliminates(P.polynomial(i,j,k),...range,S)))remain.push(bounds);
  }
  if(remain.length)throw Error('surviving boundary cells');
  results.push({word:w,kind,boundaryCells:row.open,remaining:remain.length});
 }
 return results;
}
module.exports={finish};
if(require.main===module)console.log(JSON.stringify(finish(require('./eleven-seven-saturated-mirror.json'))));
