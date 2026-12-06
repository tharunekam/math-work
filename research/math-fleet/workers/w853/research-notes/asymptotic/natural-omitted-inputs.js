"use strict";
const {approximate,grams}=require("./cutoff-350-calibration");
const {natLower}=require("./cutoff-350-small");
const {verify:omitted}=require("./natural-omitted-wick");
function verifyInputs(){
 const unit=10n**9n, C=1000001n, D=1000000n;
 const residualNumer=100000001n,residualDenom=100000000n;
 const epsNumer=(C*C-D*D)*residualNumer,epsDenom=D*D*residualDenom;
 const panels=[];
 for(const [first,last,cut,upper,floor] of [[200,224,20,31094,117],[225,249,20,31094,117],
    [250,274,22,31094,117],[275,299,22,31094,117],[300,314,24,31094,118],
    [315,324,24,31091,118],[325,349,24,31091,118]]){
   let maxEntry=0n;
   for(let n=first;n<=last;n++){
     const N=BigInt(n),a=approximate(n),g=grams(a);
     for(const [j,lowerLimit,upperLimit] of [[0,31087,upper],[1,6519,6524]]){
       const [x,y]=g[j],shift=BigInt(2*j+2)*epsNumer*y,d=y*epsDenom;
       if(100000n*(x*epsDenom-shift)<BigInt(lowerLimit)*d||
           100000n*(x*epsDenom+shift)>BigInt(upperLimit)*d)throw Error("moment at "+n);
     }
     let raw=0n;
     for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
       const value=a[i]*a[j]*BigInt(j-i);if(value>raw)raw=value;
     }
     const denom=N*unit**2n*D**2n,num=unit*C**2n*raw;
     const entry=(num+denom-1n)/denom;if(entry>maxEntry)maxEntry=entry;
   }
   if(maxEntry>1696000000n)throw Error("entry scale");
   const [x,y]=natLower(first,cut,upper,floor);
   panels.push({first,last,pairedCutoff:cut,secondTraceUnits:upper,entryUnits:1696,
      permanentLowerHundredths:floor,certifiedLowerFloorSevenPlaces:String(10000000n*x/y),maxEntryBillionths:String(maxEntry)});
 }
 return panels;
}
function verifyAll(){
 return verifyInputs().map(panel=>({panel,omitted:omitted(panel.first,panel.last,
   panel.first<250?22:26,{secondTraceUnits:panel.secondTraceUnits,entryUnits:panel.entryUnits,permanentLowerHundredths:panel.permanentLowerHundredths})}));
}
module.exports={verifyInputs,verifyAll};
if(require.main===module)console.log(JSON.stringify(verifyAll(),null,2));
