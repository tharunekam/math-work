"use strict";
function check(){
let c={moduli:0,supports:0,lengthSupportPairs:0,cosetMissingPairChecks:0,positiveGeneratorCounts:0,fullOrderThresholdChecks:0,mixedOrderThresholdChecks:0,nearSaturationChecks:0,failures:0};
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};const pop=x=>{let r=0;while(x){x&=x-1;r++}return r};
const ok=(b,msg)=>{if(!b){c.failures++;throw Error(msg)}};
for(let M=2;M<=13;M++){
 const dirs=Array.from({length:M-1},(_,i)=>i+1),orders=dirs.map(d=>M/gcd(d,M)),phi=orders.filter(t=>t===M).length;
 const tables=Array.from({length:M},(_,i)=>{let k=i+1;return dirs.map((d,j)=>{let t=orders[j],q=M/t;return Array.from({length:M},(_,a)=>{let B=0;for(let u=0;u<k;u++)B|=1<<((a+u*d)%M);return {mask:B,coset:a%q}})})});
 c.moduli++;
 for(let A=0;A<(1<<M);A++){
  let s=pop(A);c.supports++;
  for(let k=1;k<=M;k++){
   let count=0,units=0,near=0,byCoset=new Map();
   for(let j=0;j<dirs.length;j++){
    let t=orders[j],hits=new Set();
    for(let {mask,coset} of tables[k-1][j])if((A&mask)===mask)hits.add(coset);
    if(hits.size){count++;if(t===M)units++;if(t<=k+1)near++}
    if(k<t)for(let a of hits){let key=t+":"+a;if(!byCoset.has(key))byCoset.set(key,0);byCoset.set(key,byCoset.get(key)+1)}
   }
   for(let t=2;t<=M;t++)if(M%t===0&&k<t){
    let q=M/t;
    for(let a=0;a<q;a++){
     let occupied=0;for(let x=a;x<M;x+=q)if((A>>x)&1)occupied++;
     if(t-occupied>=2){let n=byCoset.get(t+":"+a)||0;ok(n<=2*(t-k-1),"missing pair bound");c.cosetMissingPairChecks++;if(n)c.positiveGeneratorCounts++}
    }
   }
   if(k>=Math.min(phi,Math.ceil((2*M-2)/3))){ok(units<=s,"full-order threshold");c.fullOrderThresholdChecks++}
   if(k>=Math.max(1,Math.ceil(M-1-phi/3))){ok(count<=s,"mixed threshold");c.mixedOrderThresholdChecks++}
   ok(near<=s,"near-saturation Hall");c.nearSaturationChecks++;c.lengthSupportPairs++;
  }
 }
}
return c;
}
console.log(JSON.stringify(check(),null,2));
