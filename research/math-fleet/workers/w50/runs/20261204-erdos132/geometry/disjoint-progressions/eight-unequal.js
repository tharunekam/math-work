/* Two remaining eight-colour unequal-step Gram lines: complete one-anchor projection. */
'use strict';
const {factor}=require('./seven-unequal-terminal.js'),{grade:fiber}=require('./saturated-observers.js');
const {sf}=require('./five-height-norms.js');
const {nztrim,diffZ,prodZ,divZ,gcdZ}=require('../six-higher-model-nine-projection.js');
const {add,sc,sq,fixed}=require('./rectangular-vertical.js');
function grade(h){
 const P=[[-4,0],[0,0],[4,0],[h-2,1],[h,1],[h+2,1]],s=[0n,1n];
 const N=P.map(([x,y])=>nztrim([BigInt(x*x),BigInt(y*y)])),m=new Map();
 for(let j=0;j<6;j++)for(let i=0;i<j;i++){const [x,y]=P[j].map((t,k)=>t-P[i][k]);const q=nztrim([BigInt(x*x),BigInt(y*y)]);m.set(q.join(),q);}
 const L=[...m.values()];if(L.length!==8)throw Error('eight old');let generic=0;const factors=new Map();
 for(const l of L)for(const n of L)for(const c of L){
  // x=X/8 and S*y=Y/8 using (0,0),(4,0),(h,1).
  const X=add([16n],diffZ(l,n)),Y=diffZ(sc(add(N[4],diffZ(l,c)),4),sc(X,h));
  const rad=diffZ(add(prodZ(s,sq(X)),sq(Y)),sc(prodZ(s,l),64));
  const checks=[[rad]];
  for(const j of [0,3,5]){
   const [x,y]=P[j],d=diffZ(sc(N[j],8),add(sc(X,2*x),sc(Y,2*y)));
   checks.push(L.map(v=>diffZ(d,sc(diffZ(v,l),8))));
  }
  let pool=null;for(const group of checks){if(group.some(v=>!v.length))continue;
   const cuts=group.flatMap(v=>factor(sf(v))).filter(v=>v.length>=2),unique=new Map(cuts.map(v=>[v.join(),v]));
   pool=pool===null?unique:new Map([...pool].filter(([k])=>unique.has(k)));if(!pool.size)break;
  }
  if(pool===null)generic++;else for(const [k,v] of pool)factors.set(k,v);
 }
 if(generic>=11)throw Error('generic saturated chart');const results=[];
 for(const f of factors.values()){
  if(f.length===2){if(f[0]>=0n)continue;const vals=L.map(v=>(v[0]||0n)*f[1]-(v[1]||0n)*f[0]);if(new Set(vals).size<8||vals.includes(0n))continue;}
  const z=fiber({id:h,p:f.map(Number),colors:8,q:[['1/4','0'],['1/2','0'],[h+'/4','0'],[h+'/8','0'],[h*h+'/16','1/16']]});
  if(z.survive)throw Error('uncleared field');results.push(z);
 }
 return {h,generic,factors:factors.size,results};
}
module.exports={grade};if(require.main===module)for(const h of [2,3])console.log(JSON.stringify(grade(h)));
