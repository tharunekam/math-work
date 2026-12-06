"use strict";
function verify(profile){
 const U=BigInt(profile.units),a=profile.values.map(BigInt),M=a.length,C=128,N=1000n;
 let slopes=[0n];for(let i=1;i<M;i++)slopes.push(BigInt(M)*(a[i]-a[i-1]));slopes.push(0n);
 const abs=a=>a<0n?-a:a;let peak=0n,tv=0n;for(let j=1;j<slopes.length;j++){if(abs(slopes[j])>peak)peak=abs(slopes[j]);tv+=abs(slopes[j]-slopes[j-1]);}
 if(peak>=4n*U||tv>=18n*U)throw Error("slope budget");
 const upper=Array.from({length:C},(_,i)=>a.slice(i*M/C,(i+1)*M/C).reduce((v,w)=>v>w?v:w)+480n);
 let scaledEntry=0n,entryArg=null;
 for(let i=0;i<C;i++)for(let j=i;j<C;j++){
  const term=upper[i]*upper[j]*BigInt(j-i+1);if(term>scaledEntry){scaledEntry=term;entryArg=[i,j];}
 }
 // exp(.012) <= 1/(1−.012).
 if(100n*scaledEntry*1000n>=178n*988n*U*U*BigInt(C))throw Error("entry bound");
 let gradient=0n,gradientArg=null;
 for(let i=0;i<C/2;i++){
   const rest=a.slice(i*M/C,M-i*M/C).reduce((v,w)=>v+w,0n);
   const numerator=(upper[i]+2000n)**2n*(rest+1480n*BigInt(M));
   if(numerator>gradient){gradient=numerator;gradientArg=i;}
 }
 // exp(.018) <= 1/(1−.018).
 if(100n*1000n*gradient>=414n*982n*U**3n*BigInt(M))throw Error("gradient bound");
 return {threshold:Number(N),profileSlopeMaxUnits:String(peak),profileSlopeVariationUnits:String(tv),entryNumerator:String(scaledEntry),entryBaseDenominator:String(BigInt(C)*U**2n),entryArg,gradientNumerator:String(gradient),gradientBaseDenominator:String(BigInt(M)*U**3n),gradientArg};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"))),null,2));
