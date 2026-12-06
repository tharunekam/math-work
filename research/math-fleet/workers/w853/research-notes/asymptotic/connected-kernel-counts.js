"use strict";
const exactTwo=require("./connected-excess-two"),expanded=require("./excess-core-catalogue");
function verify(maximum=14){
 const fac=[1n],der=[[1n]],all=[[1n,0n,0n,0n]],con=[[0n,0n,0n,0n]];
 for(let k=1;k<=maximum;k++){fac[k]=fac[k-1]*BigInt(k);der[k]=Array(k+1).fill(0n);for(let d=1;d<=k;d++)for(let l=2;l<=k;l++)der[k][d]+=fac[k-1]/fac[k-l]*(der[k-l][d-1]||0n);
  all[k]=Array(4).fill(0n);for(let a=1;a<=k;a++)for(let b=1;b<=k;b++)if(k-a-b>=0&&k-a-b<=3)all[k][k-a-b]+=der[k][a]*der[k][b];
  con[k]=all[k].slice();for(let e=0;e<=3;e++)for(let i=1;i<k;i++)for(let t=0;t<=e;t++)con[k][e]-=fac[k-1]/(fac[i-1]*fac[k-i])*con[i][t]*all[k-i][e-t];
 }
 const tabs=[null,null,expanded.catalogue(maximum,2),expanded.catalogue(maximum,3)],two=exactTwo.catalogue(maximum),rows=[];
 for(let k=1;k<=maximum;k++){if(BigInt(two.total[k])*fac[k]!==BigInt(two.unit)*con[k][2])throw Error("exact excess two count "+k);
  for(let e=2;e<=3;e++){const t=tabs[e],tot=BigInt(t.weights[k]),u=BigInt(t.unit),ref=con[k][e],excess=tot*fac[k]-u*ref;
   if(excess<0n||10000n*excess>u*(ref+fac[k]))throw Error("upper excess "+e+" at degree "+k);}
  rows.push([k,String(con[k][2]),String(con[k][3])]);}
 return {maximum,connectedLabelledPairCounts:rows,columns:["degree","excessTwo","excessThree"]};
}
module.exports={verify};
