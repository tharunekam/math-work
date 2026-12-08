'use strict';
const A=require('./low-fresh.js'),R=require('./three-new-rational.js'),Q=require('./three-new-quadratic.js'),Z=require('./three-new-terminal.js'),T=require('./three-new-hosts.js');
function run(){
 const low=A.census(),rat=Array.from({length:8},(_,i)=>R.gradeRational(i)),quad=rat.map(r=>Q.gradeQuadratic(r.i));
 if(low.best>8||rat.some(r=>r.generic>8)||quad.some(z=>z.bad.length))throw Error('unresolved signed family');
 const grown=Z.reduce(rat.flatMap(r=>r.danger.map(x=>({...x,i:r.i})))),palettes=new Map();
 for(const x of grown)for(const z of x.colors){
  const L=z.L.map(v=>{if(v.includes('/'))throw Error('unexpected irrational host label');const d=BigInt(2304*x.t[1]**2),s=BigInt(v);if(s%d!==0n)throw Error('nonintegral terminal label');return Number(s/d)}).sort((a,b)=>a-b);
  if(L.length<7)throw Error('need more than one unspecified terminal color');palettes.set(L.join(','),L);
 }
 const hosts=[...palettes.values()].map(T.terminal);if(hosts.some(x=>x.fail))throw Error('surviving physical failure');
 return {low:{signed:low.bank.length,best:low.best},rat:rat.map(r=>({...r,danger:r.danger.length})),quad,hosts};
}
if(require.main===module)console.log(JSON.stringify(run(),null,2));
module.exports={run};