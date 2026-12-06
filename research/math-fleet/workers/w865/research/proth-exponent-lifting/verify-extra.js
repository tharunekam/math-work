"use strict";
const {modpow,jacobi}=require("./verify");
const picks=[{"ell":5,"h":[1,2,3,4]},{"ell":13,"h":[1,2,3,4,5,6,7,8,9,10,11,12]},{"ell":29,"h":[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,45,17,18,19,20,21,22,23,24,25,26,27,28]}];
function verifyExtra(seed){
 const M=BigInt(seed.modulus),result=[];
 if(M%12n!==0n)throw Error("dyadic seed");
 for(const {ell,h} of picks){
   const l=BigInt(ell),H=(3n**l+1n)/4n;
   if(l%8n!==5n||H%8n!==5n||h.length!==ell-1)throw Error("sign class");
   for(let r=1;r<ell;r++){const v=BigInt(h[r-1]);if(v%l!==BigInt(r)||M%(2n*v)||M/(2n*v)<3n||modpow(2n,M/(2n*v),H)!==1n)throw Error("representative "+ell+"/"+r);}
   result.push({ell,H:String(H),representatives:h});
 }
 const examples=[];
 for(const m of [12,20,60,120]){
   const X=2n**BigInt(m),T=X*X+1n;
   if(jacobi(X,T)!==1||jacobi(X+3n,T)!==-1)throw Error("dyadic calculation");
   examples.push({order:4,parameter:m,symbol:-1});
 }
 for(const m of [60,120]){
   const Y=2n**BigInt(m),T=(Y**5n+1n)/(Y+1n);
   if(jacobi(Y,T)!==1||jacobi(Y-3n,T)!==-1)throw Error("fifth-degree calculation");
   examples.push({order:10,parameter:m,symbol:-1});
 }
 return {modulus:String(M),additionalValuations:[2,...result.map(x=>x.ell)],oddPrimeSeeds:result,directExamples:examples,originalRootVerdict:null};
}
module.exports={verifyExtra};
if(require.main===module)console.log(JSON.stringify(verifyExtra(require("./certificate.json")),null,2));
