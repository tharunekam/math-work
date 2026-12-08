'use strict';
const {enumerate,physical}=require('./four-colors.js');
const {reduce,rows}=require('./affine-flats.js');
const {gramNumerator}=require('./gram-planes.js');
const {coordinate,exactPattern}=require('./five-frames.js');
const {chart,canonical}=require('./five-banks.js');
const {grade:bank}=require('./four-color-bank-cliques.js');
const {grade:surface}=require('./six-generic-lines.js');
function grade(){
 const output=enumerate(6).out.filter(r=>r.n===6),zero=(p,b)=>reduce(p,b).every(x=>x===0);
 const lower=output.filter(z=>z.b.length===3);if(lower.length!==1||lower[0].b.join('|')!=='1,0,0,0,0,-1|0,0,1,0,0,0|0,0,0,1,0,0')throw Error('unexpected plane');
 const isolated=output.filter(r=>r.b.length===5&&physical(r)&&exactPattern(r,r.b)),shapes=[...new Map(isolated.map(v=>[canonical(coordinate(v.b)),coordinate(v.b)])).values()];
 const fixed=shapes.map(q=>{const b=chart(q);return {q,P:b.P,S:b.S,report:bank(0,0,11,b,2)};});
 const lines=output.filter(z=>z.b.length===4),contained=lines.filter(z=>[0,1,2,3].every(k=>gramNumerator(z.b,k,0)===0n));
 const modelRows=[[-4,1,3],[-4,1,0],[1,0,-1],[2,0,-3],[-2,1,0],[-2,1,-3],[0,1,-1],[0,1,-4]];
 const counts=Array(8).fill(0);let collision=0;
 for(const r of contained){
  const b=r.b;if(rows().some(q=>zero(q,b))){collision++;continue;}
  if(!zero([1,0,0,0,0,-1],b)||![-1,1].some(k=>zero([0,1,0,0,0,-k],b)&&zero([0,0,k,-1,0,0],b)))throw Error('nonparallel generic line');
  const i=modelRows.findIndex(([u,v,w])=>[-1,1].some(s=>zero([0,0,s*u,0,v,w],b)));
  if(i<0)throw Error('missing model');counts[i]++;
 }
 const continuous=counts.map((n,i)=>({n,...surface(i)}));if(continuous.some(z=>z.rationalSites+2*z.circleGenerators>=11))throw Error('generic ambient sites');
 return {patterns:output.length,rank3:lower.length,rank4:lines.length,rank5:output.filter(r=>r.b.length===5).length,isolated:isolated.length,fixed,contained:contained.length,collision,continuous};
}
module.exports={grade};if(require.main===module)console.log(JSON.stringify(grade(),null,2));
