'use strict';
const {fixedProfile}=require('./compact-terminal-profile.cjs'),{mixedParts}=require('./verify-mixed-terminal-68.cjs');
const {splitTransfer}=require('./verify-mixed-terminal-70.cjs'),{adjacentTransfer}=require('./fast-adjacent-split-transfer.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs'),{evenReflected}=require('./reflected-odd-terminal.cjs');
function verify(){
 const p=fixedProfile(3,38,2).profile,f=Object.fromEntries(p.map((t,q)=>[q,q%2?2*Math.ceil(t[0]/4):t[0]/2]));
 const parts=mixedParts(76,p,f),partCounts=parts.map(q=>[q.nParts,q.def,q.lower,q.unpaid.length]);
 if(JSON.stringify(partCounts)!==JSON.stringify([[66261,109,85,11],[54509,115,80,13]]))throw Error('partition coverage');
 const fixed=[6,8].map(q=>evenReflected(q,2*q+1));
 if(fixed.some(v=>v.rows[2*v.K+1]))throw Error('unexpected fixed component with one excess neighbor');
 const shapes=(q,n)=>enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned;
 const single=shapes(6,12).map(x=>splitTransfer(x,8,33));if(single.length!==1||single[0].affordable||single[0].markings!==1320)throw Error('one-split transfer');
 const double=[];for(const [q,n,j,cap] of [[13,25,5,25],[6,12,8,35],[10,20,8,35],[6,12,9,39],[9,18,9,39],[8,16,10,43]]){
  const A=shapes(q,n),records=A.map(x=>adjacentTransfer(x,j,cap));if(!A.length||records.some(v=>v.affordable||v.exposed))throw Error('two-split transfer');
  double.push({q,n,j,cap,records});
 }
 if(JSON.stringify(double)!==JSON.stringify(require('./double-split-extremal-transfers-76.json')))throw Error('transfer replay');
 return {parts,fixed,single,double};
}
if(require.main===module)console.log(JSON.stringify(verify()));module.exports={verify};
