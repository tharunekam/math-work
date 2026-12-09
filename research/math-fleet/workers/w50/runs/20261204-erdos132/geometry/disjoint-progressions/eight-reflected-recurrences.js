/* Reuse the fixed-anchor univariate projections on every reflected row-recurrence graph. */
'use strict';
const {U}=require('./eight-reflected-words.js'),{factor}=require('./seven-unequal-terminal.js');
const {primitiveZ,diffZ,prodZ}=require('../six-higher-model-nine-projection.js'),{add,sc,sq,fixed}=require('./rectangular-vertical.js');
const {grade:exact}=require('./eight-rank-three-exact.js');
function charts(){
 const graphs=new Map(),vertical=new Map();let identity=0;
 for(const a of U)for(const b of U)for(const c of U){
  const g=primitiveZ(a.map((v,j)=>BigInt(v+c[j]-2*b[j]-2*U[0][j])));if(!g.length){identity++;continue;}
  if(g.length===4){if(g[1]<0n)g[1]=-g[1];graphs.set(g.join(),g.map(Number));}
  else for(const f of factor(g)){if(!f[0])continue;const q=f.map(Number);
   if(q.length===2&&q[0]>0)q[0]=-q[0];else if(q.length===3&&q[1]<0)q[1]=-q[1];vertical.set(q.join(),q);}
 }
 return {identity,graphs:[...graphs.values()],vertical:[...vertical.values()]};
}
function param(ch){
 if(ch.length===4){
  const k=BigInt(ch[3]),J=ch.slice(0,3).map(v=>BigInt(-v)),O=add([k],J),C=diffZ([k],J),X=[0n,k],H=[0n,0n,k];
  return {O,q:[O,C,X,X,H],eliminated:'S'};
 }
 if(ch.length===2){const a=BigInt(-ch[0]),b=BigInt(ch[1]),O=[b*b,b*b],C=[b*b,-b*b],X=[a*b],H=[a*a];return {O,q:[O,C,X,X,H],eliminated:'d'};}
 throw Error('arithmetic fixed displacement'); 
}
function census(){const c=charts(),out=[];for(const [i,f] of [...c.graphs,...c.vertical.filter(v=>v.length===2)].entries())out.push(exact({id:i},f,param(f)));return out;}
module.exports={charts,param,census};if(require.main===module)console.log(JSON.stringify(census()));
