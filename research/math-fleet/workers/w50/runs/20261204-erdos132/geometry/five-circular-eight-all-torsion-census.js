'use strict';
const {orderBound}=require('./five-circular-eight-three-effective-bound.js'),{phi}=require('./five-circular-eight-three-effective-torsion.js'),{coreOrbits}=require('./five-circular-eight-three-fixed-cyclotomic.js');
function required(){return orderBound(420).filter(n=>n>=8&&(n<=120||2*phi(n%2?n:n/2)<=420));}
function verifyOrder(n,data){if(data.order!==n)throw Error('order mismatch');const cover=coreOrbits(n);if(cover.length!==data.orbits.length)throw Error('incomplete orbit coverage');let pairs=0,checks=0,candidates=0;
 for(let i=0;i<cover.length;i++){const row=data.orbits[i],g=cover[i];pairs+=g.length;
 if(n<=30){if(String(g)!==String(row.orbit)||row.wild.length>=4||row.concurrent.length)throw Error('bad small-order census');checks+=1568;candidates+=row.nonempty.length;continue;}
 if(String(g[0])!==String(row.representative)||g.length!==row.orbitSize||row.screenUpper!==row.checks+row.untested.length||row.wild.length+row.untested.length>=4||row.residual.length)throw Error('bad large-order census');
 const minimum=Math.max(phi(n),2*phi(row.intrinsic));if(minimum!==row.minimum)throw Error('mixed degree mismatch');checks+=row.checks;candidates+=row.nonempty.length;}
 return {order:n,corePairs:pairs,orbits:cover.length,exactGuardRecords:checks,nonemptyGuardedIndividualMasks:candidates};}
function summary(rows){const req=required();if(rows.length!==req.length||rows.some((r,i)=>r.order!==req[i]))throw Error('incomplete order bank');return {maximumOrder:1680,maximumIntrinsicOrder:840,phaseFieldDegree:420,paletteFieldDegree:105,checkedOrders:rows.length,corePairs:rows.reduce((s,t)=>s+t.corePairs,0),orbits:rows.reduce((s,t)=>s+t.orbits,0),exactGuardRecords:rows.reduce((s,t)=>s+t.exactGuardRecords,0),nonemptyGuardedIndividualMasks:rows.reduce((s,t)=>s+t.nonemptyGuardedIndividualMasks,0),uncontrolledOrders:0};}
module.exports={required,verifyOrder,summary};
if(require.main===module){const rows=required().map(n=>verifyOrder(n,require('./five-circular-eight-three-'+(n<=30?'fixed-cyclotomic':'effective-torsion')+'/order-'+n+'.json')));console.log(JSON.stringify({summary:summary(rows),orders:rows}));}