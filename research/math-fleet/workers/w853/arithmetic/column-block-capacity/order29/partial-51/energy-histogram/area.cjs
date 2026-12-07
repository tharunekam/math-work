'use strict';
function areaHistogram(n,maxEnergy){
 if(n<2||n>30||!Number.isInteger(maxEnergy)||maxEnergy<0)throw Error('inputs');
 const N=n-1,H=Math.floor(maxEnergy/2),masks=Array.from({length:n},()=>[]);
 for(let k=0;k<=N;k++){
  function split(d,t,c,e,m,total){
   if(e>2*H)return;
   if(d===n){if(t===k&&c===N-k)masks[k].push([m,total-k*(k+1)/2]);return;}
   if(t<k)split(d+1,t+1,c,e+(d-t-1)**2,m|(1<<(d-1)),total+d);
   if(c<N-k)split(d+1,t,c+1,e+(d-k-c-1)**2,m,total);
  }split(1,0,0,0,0,0);
 }
 const start=Array(H+1).fill(0n);start[0]=1n;let prev=new Map([[0,start]]);
 for(let k=1;k<=N;k++){const next=new Map();for(const [m,area] of masks[k]) {
  if(area<0||!Number.isInteger(area))throw Error('area');
  const p=Array(H+1).fill(0n);
  for(let bits=m;bits;bits&=bits-1){const q=prev.get(m^(bits&-bits));if(!q)continue;
   for(let a=area;a<=H;a++)p[a]+=q[a-area];}
  next.set(m,p);
 }prev=next;}
 return {n,maxEnergy,evenEnergy:prev.get((1<<N)-1).map(String),layers:masks.map(v=>v.length)};
}module.exports={areaHistogram};