/* Integer diagonal realizations for the 68 isolated five-colour frames. */
'use strict';
const {grade:shapes}=require('./five-frames');
const {squarefree}=require('./four-color-banks');
const {axes}=require('./four-color-axes');
const {grade:clique}=require('./four-color-bank-cliques');
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const v=a%b;a=b;b=v;}return a;}
function canonical([t,c,X,Y,H]){
 const keys=[];for(const swap of [false,true])for(const a of [-1,1])for(const b of [-1,1]){
  const q=swap?[1/t,a*b*c/t,-a*Y/t,-b*X/t,H/t]:[t,a*b*c,a*X,b*Y,H];keys.push(q.join(','));
 }return keys.sort()[0];
}
function chart([t,c,X,Y,H]){
 const ux=8,vx=8*c,xx=8*X,g=64*(t-c*c);let vy,xy,S,den=1;
 if(g){[vy,S]=squarefree(g);const n=64*(Y-c*X),d=vy*S;
  den=d/gcd(n,d);xy=n/gcd(n,d);
 }else{vy=0;[xy,S]=squarefree(64*(H-X*X));}
 let P=[[-ux*den,0],[0,0],[ux*den,0],[(xx-vx)*den,xy-vy*den],[xx*den,xy],[(xx+vx)*den,xy+vy*den]];
 const fact=P.flat().reduce(gcd,0);P=P.map(r=>r.map(x=>x/fact));
 const U=P[2],V=[P[5][0]-P[4][0],P[5][1]-P[4][1]],Z=P[4],dot=(a,b)=>a[0]*b[0]+S*a[1]*b[1],M=dot(U,U);
 if([dot(V,V),dot(U,V),dot(Z,U),dot(Z,V),dot(Z,Z)].some((v,i)=>v!==M*[t,c,X,Y,H][i]))throw Error('Gram chart mismatch');
 return {P,S};
}
function gradeAll(){
 const seq=[...new Map(shapes().isolated.map(r=>[canonical(r.q),r.q])).values()];return seq.map((q,id)=>{
  const board=chart(q),shared=axes(board.P,board.S).filter(x=>x.pairs.length===3);
  return {id,q,board,axes:shared,grade:clique(0,0,11-3*shared.length,board,3)};
 });
}
module.exports={gcd,canonical,chart,gradeAll};
if(require.main===module)console.log(JSON.stringify(gradeAll(),null,2));
