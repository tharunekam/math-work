'use strict';
const {fixedProfile}=require('./compact-terminal-profile.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {smallK,shortPowerLift,checkWord}=require('./verify-principal-and-cusp-through-50.cjs');
const {mixedParts,adjacentSplitTransfer}=require('./verify-mixed-terminal-68.cjs');
const {rotatedCuspCandidates}=require('./verify-mixed-terminal-70.cjs');
const {evenReflected}=require('./reflected-odd-terminal.cjs');
function verify(){
 const crossing=rotatedCuspCandidates(29,1341),repairs=[];
 for(const [n,ks] of crossing.byLevel)for(const k of ks){
  const t=smallK(n,k);if(t.diameterTooLarge){repairs.push([n,k,'volume']);continue;}
  const w=shortPowerLift(n,k,k);if(!w)throw Error('unrepaired crossing');
  checkWord(n,k,w);repairs.push([n,k,w.length]);
 }
 if(crossing.rowCount!==1664080||crossing.matrices!==29340||repairs.length!==5359)throw Error('short crossing census');
 const profile=fixedProfile(3,35,2).profile,minimum=Object.fromEntries(profile.map((x,q)=>[q,q%2?2*Math.ceil(x[0]/4):x[0]/2]));
 const parts=mixedParts(72,profile,minimum);
 const expected=[[[5,[25],6],[8,[19],6],[9,[17],6],[13,[9],6],[16,[3],6],[17,[1],6]],[[0,[17,17],4],[0,[22,6,6],2],[8,[6,6,6],4],[8,[9,9],4],[9,[8,8],4],[11,[6,6],4],[16,[1,1],4],[17,[],12]]];
 if(JSON.stringify(parts.map(r=>r.unpaid.map(z=>[z.j,z.parts,z.gap])))!==JSON.stringify(expected))throw Error('unaccounted split partition');
 const fixedSix=evenReflected(6,13);if(fixedSix.rows[13]?.[1])throw Error('fixed nonminimal six');
 const transfers=[];for(const [q,n,j,b] of [[6,12,8,35],[9,18,8,35],[8,16,9,39]]){
  const all=enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned;
  const v=all.map(a=>adjacentSplitTransfer(a,j,b));if(v.some(x=>x.affordable))throw Error('double-split transfer');
  transfers.push([q,n,j,b,v]);
 }return {radius:crossing.radius,rows:crossing.rowCount,height:crossing.H,rawCandidates:crossing.matrices,repairs,parts,fixedSix,transfers};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify};
