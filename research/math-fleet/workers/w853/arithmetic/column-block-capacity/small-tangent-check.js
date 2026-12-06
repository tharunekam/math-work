"use strict";
const {makeTangent,logBounds}=require("./tangent");
function per(f){
 const n=f.length,N=2**n,dp=Array(N).fill(0n);dp[0]=1n;
 for(let s=0;s<N-1;s++){let i=0;for(let v=s;v;v&=v-1)i++;for(let j=0;j<n;j++)if(!(s&(1<<j)))dp[s|(1<<j)]+=dp[s]*BigInt(f[Math.abs(i-j)]);}
 return dp[N-1];
}
function run(){
 let tested=0,prefixTests=0;
 for(let n=4;n<=8;n++){
   const id=Array.from({length:n},(_,i)=>i),natural=per(id),k=Math.min(Math.floor(n/2)-1,Math.max(1,Math.round(21*n/61))),g=[k,Math.floor(n/2)-k,n-Math.floor(n/2)-k,k];
   const profiles=[id,id.map((d,i)=>i?1:0),id.map((d,i)=>i?16*(n-i)+1:0)];
   const planes=profiles.map(p=>makeTangent(p,g,natural)).filter(Boolean);
   if(planes.length!==profiles.length)throw Error("small tangents");
   const f=id.slice(),unit=1n<<70n;
   function visit(d){
     if(d===n){
       const exact=logBounds(per(f),natural)[1]*unit;
       for(const p of planes){
         if(p.lower(f)>exact)throw Error("leaf exceeds permanent");
         const prefix=f.map((x,i)=>x<=2?x:0);
         if(p.lower(prefix)>p.lower(f))throw Error("rearrangement exceeds completion");
         tested++;prefixTests++;
       }
       return;
     }
     for(let j=d;j<n;j++){[f[d],f[j]]=[f[j],f[d]];visit(d+1);[f[d],f[j]]=[f[j],f[d]];}
   }
   visit(1);
 }
 return {exactPermanentComparisons:tested,partialCompletionComparisons:prefixTests,highestOrder:8,originalRootVerdict:null};
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(),null,2));
