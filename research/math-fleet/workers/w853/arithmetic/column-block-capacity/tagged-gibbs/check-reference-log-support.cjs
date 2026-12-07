"use strict";
function run(){
 function permutations(n){
   const rows=[],a=[],used=new Set();
   function rec(){if(a.length===n){rows.push(a.slice());return;}for(let v=0;v<n;v++){if(used.has(v)) continue;used.add(v);a.push(v);rec();a.pop();used.delete(v);}}rec();return rows;
 }
 function weight(f,p){return p.reduce((a,j,i)=>a*BigInt(f[Math.abs(i-j)]),1n);}
 const counts={profilesCompared:0,strict:0,equality:0,identityPairs:0};
 for(let n=0;n<=5;n++){
   const ders=permutations(n).filter(p=>p.every((v,i)=>v!==i));
   const f0=Array.from({length:Math.max(1,n)},(_,i)=>i);
   const profiles=[f0,[...f0].map((v,i)=>i?n-i:0),[...f0].map((v,i)=>i?1:0),[...f0].map((v,i)=>i?1+(i*i%(n-1)):0)];
   for(const f of profiles)for(const g of profiles){
     const b=ders.map(p=>weight(f,p)),t=ders.map(p=>weight(g,p)),B=b.reduce((x,y)=>x+y,0n),T=t.reduce((x,y)=>x+y,0n);
     if(B>0n){
       let left=B**B,right=T**B;
       for(let i=0;i<b.length;i++){left*=t[i]**b[i];right*=b[i]**b[i];}
       if(left>right)throw Error("log support inequality");
       if(left<right)counts.strict++;else counts.equality++;
       if(f===g){if(left!==right)throw Error("reference equality");counts.identityPairs++;}
     }else {if(T!==0n||n!==1)throw Error("zero-mass convention");counts.equality++;}
     counts.profilesCompared++;
   }
 }
 return counts;
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
