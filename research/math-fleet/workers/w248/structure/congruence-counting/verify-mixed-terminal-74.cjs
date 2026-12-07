'use strict';
const {fixedProfile}=require('./compact-terminal-profile.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {mixedParts}=require('./verify-mixed-terminal-68.cjs');
const {splitTransfer}=require('./verify-mixed-terminal-70.cjs');
function verify(){
 const p=fixedProfile(3,37,2).profile,fixed=Object.fromEntries(p.map((r,q)=>[q,q%2?2*Math.ceil(r[0]/4):r[0]/2]));
 const parts=mixedParts(74,p,fixed),expected=[[54509,93,75,21],[44624,90,54,0]];
 if(JSON.stringify(parts.map(x=>[x.nParts,x.def,x.lower,x.unpaid.length]))!==JSON.stringify(expected))throw Error('partitions');
 const rows=[[13,25,5,23],[10,20,8,33],[6,12,8,33],[6,12,9,37],[9,18,9,37],[8,16,10,41]],marks=[6483047,15389644,1320,396,666518,57816],affordable=[0,100,0,0,156,500];
 const transfers=rows.map(([q,n,j,cap],i)=>{
  const A=enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned;
  const records=A.map(x=>splitTransfer(x,j,cap)),sum=k=>records.reduce((t,r)=>t+r[k],0);
  if(!records.length||sum('markings')!==marks[i]||sum('affordable')!==affordable[i]||sum('exposed'))throw Error('marked transfer '+[q,n,j,cap,sum('markings'),sum('affordable'),sum('exposed')]);
  return {q,n,j,cap,records};
 });
 return {parts,transfers};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify};
