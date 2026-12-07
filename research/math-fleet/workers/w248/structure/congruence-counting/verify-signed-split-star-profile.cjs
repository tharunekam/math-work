'use strict';
const {splitProfile}=require('./signed-split-star-profile.cjs');
function mixedParts(m,table,fixed){
 const all=[];for(const s of [2,4]){let p=(m-s)/2;let nParts=0,def=0,lower=0;
 const unpaid=[];for(let j=0;2*j<=p;j++){function step(left,cap,parts,cost){
   if(left){for(let q=1;q<=Math.min(cap,left);q++)step(left-q,q,[...parts,q],cost+table[q][0]);return;}
   nParts++;if(cost>=2*m)return;def++;
   let cnt=new Map;for(let x of parts)cnt.set(x,1+(cnt.get(x)||0));let base=cost;
   for(const [q,t]of cnt)if(t%2)base+=2*((fixed[q]??table[q][0]/2)-table[q][0]/2);
   if(base>=2*m)return;lower++;
   let allFixed=cnt.size===parts.length,isolated=0,lf=allFixed?2*s:0;
   if(base+isolated+lf<2*m)unpaid.push({j,parts,base,gap:2*m-base,allFixed,isolated,lf});
 }step(p-2*j,p,[],2*table[j][s/2]);}
 all.push({m,s,nParts,def,lower,unpaid});}return all;
}

function verify(){const q=splitProfile(3,48,2,true),r=splitProfile(3,48,2,false),z=require('./signed-split-star-profile.json');const fixed=Object.fromEntries(q.profile.map((v,k)=>[k,k%2?2*Math.ceil(v[0]/4):v[0]/2]));const levels=[];for(let m=72;m<=96;m+=2)levels.push({m,parts:mixedParts(m,q.profile,fixed)});if(JSON.stringify({complete:q,partial:r,levels})!==JSON.stringify(z))throw Error('marked stars or partition mismatch');return {round:q.round,rows:q.profile.length,levels:levels.map(v=>[v.m,...v.parts.map(w=>w.unpaid.length)])};}if(require.main===module)console.log(JSON.stringify(verify()));module.exports={verify,mixedParts};
