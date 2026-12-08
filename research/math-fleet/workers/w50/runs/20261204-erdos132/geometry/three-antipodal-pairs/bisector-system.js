'use strict';
const P=require('../five-chord/projection.js'),A=require('../five-chord/one-old-axial.js'),{drop}=require('../five-chord/coprime-filter.js');
const {C,T,add,sub,mul,scale,sq,gcd,quo,divide,key}=P;
const old=[[4,0,0,0],[2,1,0,0],[2,-1,0,0],[2,0,1,0],[2,0,-1,0],[2,0,0,1],[2,0,0,-1]].map(x=>x.map(C));
const B=[add(C(1),scale(sq(T),2)),sq(T),[],[]],X=[scale(T,2),T,[],[]],Z=[[],[],T,T];
const spoke=[X,X,Z,Z].map((q,j)=>B.map((b,i)=>j%2?sub(b,q[i]):add(b,q[i])));
function det(m){
 return add(sub(mul(m[0][0],sub(mul(m[1][1],m[2][2]),mul(m[1][2],m[2][1]))),mul(m[0][1],sub(mul(m[1][0],m[2][2]),mul(m[1][2],m[2][0])))),mul(m[0][2],sub(mul(m[1][0],m[2][1]),mul(m[1][1],m[2][0]))));
}
function chart(missing,labels){
 const used=[0,1,2,3].filter(i=>i!==missing);
 const lines=used.map((j,k)=>spoke[j].map((v,i)=>sub(v,old[labels[k]][i])));
 const coeff=lines.map(q=>q.slice(1)),rhs=lines.map(q=>scale(q[0],-1));
 const d=det(coeff),num=[0,1,2].map(i=>det(coeff.map((q,j)=>q.map((x,k)=>k===i?rhs[j]:x))));
 return {missing,labels,lines,coeff,rhs,d,num};
}
function gram([a,b,c],d){
 return sub(add(scale(mul(sq(d),d),4),mul(a,mul(b,c))),mul(d,add(add(sq(a),sq(b)),sq(c))));
}
function affine(q,z,d){return q.slice(1).reduce((c,x,i)=>add(c,mul(x,z[i])),mul(q[0],d))}
function full(row){
 const common=row.num.reduce((g,q)=>gcd(g,q),row.d);
 const z=row.num.map(v=>divide(v,common)),d=divide(row.d,common),base=old.map(q=>affine(q,z,d)),sp=spoke.map(q=>affine(q,z,d));
 const bad=[row.d,d,T,sub(mul(sq(T),add(scale(d,2),z[0])),d),...base,...sp];
 for(let i=0;i<7;i++)for(let j=0;j<i;j++)bad.push(sub(base[i],base[j]));
 for(let i=0;i<4;i++)for(let j=0;j<i;j++)bad.push(sub(sp[i],sp[j]));
 if(bad.some(b=>!b.length))return null;
 const F=drop(gram(z,d),bad);
 if(F.length===1)return null;
 return {z,d,F:A.squarefree(F),missing:row.missing,labels:row.labels};
}
function splitCases(){
 const fulls=[],singular=[];
 for(const miss of [0,2])for(let i=0;i<7;i++)for(let j=0;j<7;j++)if(i!==j)for(let k=0;k<7;k++)if(k!==i&&k!==j){
   const row=chart(miss,[i,j,k]);
   if(row.d.length){const r=full(row);if(r)fulls.push(r)}
   const p=row.num.reduce((g,x)=>gcd(g,x),row.d);
   const F=drop(p,[T]);
   if(F.length!==1)singular.push({row,F:A.squarefree(F)});
 }
 return {fulls,singular};
}
module.exports={old,B,X,Z,spoke,det,chart,gram,affine,full,splitCases};
