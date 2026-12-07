'use strict';
const {fixedProfile}=require('./compact-terminal-profile.cjs'),{mixedParts}=require('./verify-mixed-terminal-68.cjs');
const {evenReflected}=require('./reflected-odd-terminal.cjs'),{enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {singleTransfer}=require('./fast-single-split-transfer.cjs'),{adjacentTransfer}=require('./fast-adjacent-split-transfer.cjs');
const ledger=require('./single-split-extremal-transfers-78.json'),near=require('./verify-near-left-translation-at-78.cjs');
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(){
 const t=fixedProfile(3,39,2).profile,f=Object.fromEntries(t.map((r,q)=>[q,q%2?2*Math.ceil(r[0]/4):r[0]/2])),parts=mixedParts(78,t,f);
 if(!eq(parts.map(r=>[r.nParts,r.def,r.lower,r.unpaid.length]),[[80524,149,117,33],[66261,146,94,2]]))throw Error('partitions');
 const fixed=evenReflected(38,69);if(!eq(fixed,require('./fixed-even-38-through-69.json'))||Object.values(fixed.rows).some(r=>r[1]))throw Error('fixed 38');
 const transfers=[];for(const {q,n,j,cap,records} of ledger){const A=enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned;
  const r=A.map(x=>singleTransfer(x,j,cap));if(!eq(r,records))throw Error('transfer replay');
  const survivors=r.reduce((a,x)=>a+x.exposed,0);if(survivors!==(q===13&&j===6?60:0))throw Error('exposed markings');
  transfers.push({q,n,j,cap,shapes:r.length,markings:r.reduce((s,x)=>s+x.markings,0),affordable:r.reduce((s,x)=>s+x.affordable,0),survivors});
 }
 const h=near.verify();if(!eq(h,require('./marked-left-translations-at-78.json')))throw Error('left-translation rescue');
 const six=enumerateCandidates(6,false,{closedMin:12,closedMax:12,slack:1,shapesOnly:true}).owned;
 const double=six.map(x=>adjacentTransfer(x,8,35));if(six.length!==1||double[0].affordable||double[0].markings!==810)throw Error('four-split residual');
 return {parts,fixed,transfers,near:h.records.length,double};
}
if(require.main===module)console.log(JSON.stringify(verify()));module.exports={verify};
