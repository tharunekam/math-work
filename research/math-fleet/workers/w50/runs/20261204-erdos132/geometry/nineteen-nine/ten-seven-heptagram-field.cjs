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
function run(data,extra=5){const S=1<<20,out=[];
 for(const row of data){if(!row.open)continue;const w=row.word,kind=kindFor(w),P=projection(w),remaining=[],hw=kind===4?equalHeights():null;let tested=0;
 function visit(bounds,level){tested++;const a=bounds.slice(0,2),b=bounds.slice(2);if(hw&&eliminates(hw,...a,S))return;const q=ranks([...w].map(Number),a,b);if(!q)return;const z=P?.index===0?a:b;
 if(!admitsFour(q.p,q.L,(i,j,k)=>!P||!eliminates(P.polynomial(i,j,k),...z,S),-1,3))return;
 if(level===extra){remaining.push(bounds);return;}const A=(a[0]+a[1])/2,B=(b[0]+b[1])/2;for(const u of [[a[0],A],[A,a[1]]])for(const v of [[b[0],B],[B,b[1]]])visit([...u,...v],level+1);}
 for(const b of row.boxes)visit(b,0);out.push({word:w,kind,tested,remaining});}return out;}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(require('./ten-seven-saturated-heptagram-boxes.json'),Number(process.argv[2]||5))));