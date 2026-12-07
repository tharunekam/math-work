'use strict';
const {system}=require('./restoration.cjs');
function centerMaxima(word){
 const g=system(12,word),V=Array.from({length:12},(_,v)=>v),max=[];
 for(const z of V){const T=V.filter(i=>i!==z),n=T.map(x=>T.reduce((m,y,i)=>m|g.bits[1<<x|1<<y|1<<z]<<i,0)),alpha=new Uint8Array(2048);
 for(let U=1;U<2048;U++){const i=31-Math.clz32(U&-U),r=U&(U-1);alpha[U]=Math.max(alpha[r],1+alpha[r&~n[i]]);}max.push(alpha[2047]);}return max;
}
module.exports={centerMaxima};
