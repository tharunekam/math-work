"use strict";
const energyEdges=function energyEdges(F,cap=175){
 const seenR=new Set(F.map(v=>v[0])),seenK=new Set(F.map(v=>v[1])),ids=Array.from({length:30},(_,i)=>i+1),R=ids.filter(i=>!seenR.has(i)),K=ids.filter(i=>!seenK.has(i));
 let base=F.reduce((s,[d,k])=>s+(d-k)**2,0);for(let i=0;i<R.length;i++)base+=(R[i]-K[i])**2;
 return {R,K,base,perRow:R.map((d,i)=>{let up=i,low=i,v=base;
 for(let j=i+1;j<R.length;j++){v+=2*(R[j]-d)*(K[j]-K[j-1]);if(v>cap)break;up=j;}
 v=base;for(let j=i-1;j>=0;j--){v+=2*(d-R[j])*(K[j+1]-K[j]);if(v>cap)break;low=j;}
 return base>cap?null:[low,up];})};};
const restricted=function restricted(q,F,z){
const B=BigInt,G=65536n;if(z.base>175)return null;let c=G*(B(q.base)+F.reduce((s,[d,k])=>s+B(q.cost[d][k]),0n))+z.R.reduce((s,d)=>s+B(q.c[d]),0n);
const chosen=new Set();let lo=c,hi=c;
for(let j=0;j<z.K.length;j++){let i0=-1;for(let i=0;i<z.R.length;i++)if(!chosen.has(i)&&z.perRow[i][0]<=j&&(i0<0||q.s[z.R[i]]>q.s[z.R[i0]]))i0=i;if(i0<0)throw Error('left');chosen.add(i0);lo+=B(q.s[z.R[i0]])*B(q.y[z.K[j]]);}
chosen.clear();for(let j=z.K.length-1;j>=0;j--){let i0=-1;for(let i=0;i<z.R.length;i++)if(!chosen.has(i)&&z.perRow[i][1]>=j&&(i0<0||q.s[z.R[i]]<q.s[z.R[i0]]))i0=i;if(i0<0)throw Error('right');chosen.add(i0);hi+=B(q.s[z.R[i0]])*B(q.y[z.K[j]]);}
return lo>hi?lo:hi;};
module.exports={energyEdges,restricted};
