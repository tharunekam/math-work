"use strict";
const {distanceMinor,outerSwap}=require('./distance-minor');
function subset(n,removeR=[],removeC=[],outer=false){
 const rows=Array.from({length:n},(_,i)=>i).filter(i=>!removeR.includes(i)),cols=Array.from({length:n},(_,i)=>i).filter(i=>!removeC.includes(i));const z=cols.length,d=Array(2**z).fill(0n);d[0]=1n;
 for(let mask=1;mask<d.length;mask++){let size=0;for(let u=mask;u;u&=u-1)size++;const i=rows[size-1];for(let b=mask;b;b&=b-1){const v=b&-b,j=cols[31-Math.clz32(v)];let w=Math.abs(i-j);if(outer&&w===n-1)w=n-2;else if(outer&&w===n-2)w=n-1;d[mask]+=d[mask^v]*BigInt(w);}}
 return d.at(-1);
}
function check(){
 let all=0,random=0;for(let n=0;n<=6;n++)for(let r=0;r<2**n;r++)for(let c=0;c<2**n;c++){
  const R=[],C=[];for(let i=0;i<n;i++){if(r>>i&1)R.push(i);if(c>>i&1)C.push(i);}if(R.length!==C.length)continue;
  if(distanceMinor(n,R,C)!==subset(n,R,C))throw Error('exhaustive mismatch '+JSON.stringify([n,R,C]));all++;}
 let rng=137508;function pick(x){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng%x;}
 for(let n=7;n<=12;n++)for(let j=0;j<24;j++){const k=pick(n+1),choose=()=>{const idx=new Set();while(idx.size<k)idx.add(pick(n));return [...idx];};
  const r=choose(),c=choose();if(distanceMinor(n,r,c)!==subset(n,r,c))throw Error('random mismatch');random++;}
 for(let n=3;n<=16;n++){let y=outerSwap(n);if(BigInt(y.natural)!==subset(n)||BigInt(y.swap)!==subset(n,[],[],true))throw Error('outer mismatch at '+n);}
 return {exhaustive_minors:all,random_minors:random,direct_outer_through:16};
}
module.exports={subset,check};