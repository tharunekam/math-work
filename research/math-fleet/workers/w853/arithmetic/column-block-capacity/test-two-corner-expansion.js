"use strict";
const {minorWithOmissions}=require("./sparse-inner-minors");
const {evaluate}=require("./two-corner-expansion");
function direct(n,f,R,C){
 const rr=Array.from({length:n},(_,i)=>i).filter(i=>!R.includes(i)),cc=Array.from({length:n},(_,i)=>i).filter(i=>!C.includes(i));
 const a=Array(1<<rr.length).fill(0n);a[0]=1n;
 for(let m=1;m<a.length;m++){let i=-1;for(let p=m;p;p&=p-1)i++;for(let j=0;j<cc.length;j++)if(m&(1<<j))a[m]+=a[m^(1<<j)]*BigInt(f[Math.abs(rr[i]-cc[j])]);}
 return a[a.length-1];
}
function check(){
 let minorChecks=0,mixedChecks=0,s=134231;
 const random=m=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return s%m;};
 function shuffle(a){for(let i=a.length-1;i>0;i--){let j=random(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
 for(let n=6;n<=13;n++){
   const f=Array.from({length:n},(_,i)=>i);[f[1],f[2]]=[2,1];const inner=f.slice(0,3),all=Array.from({length:n},(_,i)=>i);
   for(let t=0;t<35;t++){
     const k=random(Math.min(n,6)),R=shuffle(all.slice()).slice(0,k),C=shuffle(all.slice()).slice(0,k);
     if(minorWithOmissions(n,inner,R,C)!==direct(n,f,R,C))throw Error("omitted minor");
     minorChecks++;
   }
   const cache={};
   for(let t=0;t<10;t++){
     const h=Math.min(Math.floor(n/2),3),tail=shuffle(f.slice(n-h)),v=f.slice(0,n-h).concat(tail);
     if(evaluate(n,inner,tail,cache).permanent!==String(direct(n,v,[],[])))throw Error("corner expansion");
     mixedChecks++;
   }
 }
 return {minorChecks,mixedChecks,largestOrder:13,originalRootVerdict:null};
}
module.exports={check};
if(require.main===module)console.log(JSON.stringify(check()));
