'use strict';
const H=require('./three-old-subsets.js'),P=require('../five-chord/projection.js'),{clique}=require('../five-chord/clique.js'),{eqTester}=require('../five-chord/grade.js');
const {C,add,sub,mul,sq,scale,key}=P;
function extend(F,root,known){
 const eq=eqTester(F,root),equal=(a,b)=>eq(H.subF(a,b)),den=known.reduce((x,y)=>mul(x,y.d),C(1));
 const values=known.map((v,i)=>known.reduce((x,y,j)=>i===j?x:mul(x,y.d),v.n));
 const M=scale(den,3),sites=[];
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++){
   const x=sub(values[j],values[i]),y=sub(values[k],values[j]);
   const r=sub(H.norm(x,y),mul(M,sub(add(values[i],add(values[j],values[k])),M)));
   if(!eq(r))continue;
   const c={x,y,d:M};
   if(!H.sites.slice(3).every(p=>{const d=H.dist(p,c);return known.some(u=>equal(u,d))}))continue;
   sites.push(c);
 }
 const edge=sites.map((p,i)=>sites.map((q,j)=>i>j?known.some(v=>equal(v,H.dist(p,q))):false));
 for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++)edge[j][i]=edge[i][j];
 return {possible:sites.length,maximum:clique(sites.map((_,i)=>i),edge)};
}
module.exports={extend};
