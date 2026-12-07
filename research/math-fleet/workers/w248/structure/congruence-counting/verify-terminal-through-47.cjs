'use strict';
const {reflected}=require('./reflected-odd-terminal.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {nearScreen}=require('./verify-separated-paired-22.cjs');
const {fixedProfile}=require('./compact-terminal-profile.cjs');
function verify(){
 const connected=[17,19,21,23,25,27,29,31].map(k=>reflected(k));
 if(connected.some(x=>x.stats.withBoth))throw Error('unresolved connected case');
 const profile=fixedProfile(3,23,0).profile.map(r=>r[0]/2),partitions=[];
 function visit(rem,cap,parts,paid){
   if(!rem){if(parts.length>1&&paid<46)partitions.push([parts,paid]);return;}
   for(let j=1;j<=Math.min(rem,cap);j++)visit(rem-j,j,[...parts,j],paid+profile[j]);
 }
 visit(23,23,[],0);
 const halfAtNine=reflected(9,18,{shapes:true}).shapes.length;
 if(halfAtNine)throw Error('nine-site symmetric exception');
 function shapes(k,n){
  return enumerateCandidates(k,false,{closedMin:n,closedMax:n,slack:n-2*k+1,shapesOnly:true}).owned;
 }
 const near=[];
 for(const [k,n,h,m,hi]of [[17,32,6,12,6],[17,32,6,13,4],[22,41,1,4,4]]){
   const A=k%2?reflected(k,n,{shapes:true}).shapes.filter(x=>x.size===n).map(x=>x.A):shapes(k,n),B=shapes(h,m);
   const result=nearScreen(A,B,k,h,n,m,3,hi);
   if(result.withBoth||result.compatible||!result.disjoint)throw Error('near case');
   near.push({k,n,h,m,hi,A:A.length,B:B.length,...result});
 }
 return {formalRange:{nMin:4,lastPopulationMax:47,connectedOddSites:[17,19,21,23,25,27,29,31]},connected,partitions,halfAtNine,near};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify};
