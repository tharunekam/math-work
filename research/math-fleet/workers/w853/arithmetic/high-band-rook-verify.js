"use strict";
const {highCoefficientSequence}=require("./high-band-rook");
const {bandRookCoefficients}=require("./band-rook-coefficients");
function certify(maxR=8) {
  const results=[];
  for(let r=0;r<=maxR;r++){
    const N=24*r+12,a=highCoefficientSequence(N,1,r),b=highCoefficientSequence(N,2,r);
    const dif=a.map((v,i)=>v-b[i]),residues=[];
    for(let n=Math.max(3,r);n<=Math.min(14,N);n++){
      const profile=Array.from({length:n},(_,j)=>j===2?1:j);
      for(let d of [1,2])if([a,b][d-1][n]!==bandRookCoefficients(profile,d)[n-r])throw Error("full subset cross-check");
    }
    for(let j=0;j<4;j++){
      const start=12*r+1+j,first=[];let part=[];
      for(let n=start;n<=N;n+=4)part.push(dif[n]);
      while(part.length){first.push(part[0]);part=part.slice(1).map((x,k)=>x-part[k]);}
      if(!first.every(x=>x>=0n)||!first.slice(3*r+1).every(x=>x===0n))throw Error("Newton signs or degree");
      residues.push({start,newton:first.map(String)});
    }
    if(dif.slice(3).some(x=>x<0n))throw Error("direct sign");
    results.push({r,N,residues,earlyFrom3:dif.slice(3,12*r+1).map(String)});
  }
  return {definition:"Coefficient difference [x^(n-r)] for per(B+x E_1) minus per(B+x E_2)",maxR,allOrders:true,proof:"high-band-rook.md",results};
}
module.exports={certify};
if(require.main===module)console.log(JSON.stringify(certify(),null,2));
