"use strict";
const {certify,columnWeights}=require("./four-block-certificate");
function groups(n){const k=Math.round(21*n/61),h=Math.floor(n/2);return[k,h-k,n-h-k,k];}
function panel(n,natural,lower=20,upper=55){
 const f=Array.from({length:n},(_,i)=>i),g=groups(n),records=[];
 for(let a=1;a<n;a++)for(let b=a+1;b<n;b++){let L=2*(b-a)**2;
 if(1000*L<lower*n*n||1000*L>upper*n*n)continue;
 [f[a],f[b]]=[f[b],f[a]];const w=columnWeights(f),r=certify(f,w,g,natural);records.push({a,b,weights:w,...r});[f[a],f[b]]=[f[b],f[a]];
 }
 return {order:n,groups:g,displacementThousandths:[lower,upper],tested:records.length,strict:records.filter(x=>x.status==="strict").length,records};
}
module.exports={panel,groups};