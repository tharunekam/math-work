'use strict';
const {evenReflected}=require('./reflected-odd-terminal.cjs');
const regions=[
 {axis:'fixed',cap:69},
 {axis:'fixed',cap:70,minCost:70,states:[0,1,2,3]},
 {axis:'fixed',cap:70,minCost:70,states:[12,13,14,15]},
 {axis:'fixed',cap:71,minCost:71,states:[1]},
 {axis:'fixed',cap:71,minCost:71,states:[2]},
 {axis:'swapped',cap:68},
 ...[[0,2],[3,6],[7,11],[12,15],[16,18]].map(indices=>({axis:'swapped',cap:70,minCost:70,indices}))
];
function verifyRegion(i){
 if(!Number.isInteger(i)||!regions[i])throw Error('region index');
 const {cap,...opts}=regions[i],r=evenReflected(36,cap,opts);
 if(r.stats.withBoth||Object.values(r.rows).some(v=>v[4]))throw Error('surviving two-mark placement at '+i);
 return {index:i,region:regions[i],result:r};
}
function calibrate(K=12){
 const combined=evenReflected(K),by={};for(let i=0;i<=2*K-1;i++)for(const axis of ['fixed','swapped']){
  const r=evenReflected(K,i,{axis,minCost:i});for(const [k,v] of Object.entries(r.rows)){const w=by[k]||=(new Array(5).fill(0));v.forEach((x,j)=>w[j]+=x);}
 }
 if(JSON.stringify(by)!==JSON.stringify(combined.rows))throw Error('decomposition');return {K,rows:by};
}
if(require.main===module)console.log(JSON.stringify(process.argv[2]==='--calibrate'?calibrate():verifyRegion(Number(process.argv[2]))));
module.exports={regions,verifyRegion,calibrate};
