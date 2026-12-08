/* Five-colour progression frames. Cubic content and physical isolated coordinates. */
'use strict';
const {rows,extend}=require('./affine-flats');
const {enumerate,physical}=require('./four-colors');
const {gramNumerator}=require('./gram-planes');
function coordinate(b){return b.map((v,i)=>-v[5]/v[i]);}
function exactPattern(r,b){
 const q=coordinate(b),v=rows().map(row=>row.reduce((s,x,i)=>s+x*(i===5?1:q[i]),0));
 const seen=[];return v.map(x=>{if(!seen.includes(x))seen.push(x);return seen.indexOf(x);}).join('')===r.w;
}
function grade(){
 const raw=enumerate(5).out.filter(r=>r.n===5),curve=[],isolated=[],bad=[];
 for(const r of raw){
  if(r.b.length===5){if(physical(r)&&exactPattern(r,r.b))isolated.push({...r,q:coordinate(r.b)});continue;}
  if(r.b.length!==4)throw Error('unexpected dimension');
  if([0,1,2,3].every(i=>gramNumerator(r.b,i,0)===0n)){curve.push(r);continue;}
  const zeroX=r.b.some(v=>v.join()==='0,0,1,0,0,0'),zeroY=r.b.some(v=>v.join()==='0,0,0,1,0,0'),zeroC=r.b.some(v=>v.join()==='0,1,0,0,0,0');
  let extra=[];
  if(zeroX&&zeroY&&r.b.some(v=>v.join()==='1,0,0,0,0,-1'))extra=[[0,1,0,0,0,1],[0,1,0,0,0,-1]];
  else if(zeroC&&r.b.some(v=>v.join()==='1,0,0,0,0,-1')&&r.b.some(v=>v[2]===2&&Math.abs(v[5])===1)&&r.b.some(v=>v[3]===2&&Math.abs(v[5])===1))extra=[[0,0,0,0,2,-1]];
  else throw Error('uncovered nonidentity Gram line');
  for(const row of extra){const b=extend(r.b,row);if(b&&b.length===5&&physical({...r,b})&&exactPattern(r,b))isolated.push({...r,b,q:coordinate(b)});}
 }
 return {affinePatterns:raw.length,rank5:raw.filter(r=>r.b.length===5).length,rank4:raw.filter(r=>r.b.length===4).length,curve,isolated};
}
module.exports={coordinate,exactPattern,grade};
if(require.main===module)console.log(JSON.stringify(grade(),null,2));
