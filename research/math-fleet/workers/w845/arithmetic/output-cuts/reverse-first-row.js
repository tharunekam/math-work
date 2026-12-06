"use strict";
const {ghost}=require("./first-row-ghost");
function freeOutput(first,N,options={}){
 const {cap=10000000,p=1000003,emit=null}=options;
 if(first.length<N)throw Error("short fixed first row");
 const target=ghost([1,...Array.from(first.slice(0,N),x=>x==="+"?1:-1)],p);
 const parity=new Uint8Array(N+1);parity[0]=1;
 for(let k=1;k<=9;++k)for(let j=k;j<=N;++j)parity[j]^=parity[j-k];
 const c=new Int8Array(N+1),u=new Int32Array(N+1),piv=new Uint8Array(N+1),counts=Array(N+1).fill(0);
 c[0]=1;for(let n=1;n<=N;++n)piv[n]=(n%2&&n%3&&n%5&&n%7)?1:0;
 let visited=0,complete=true,common=null;
 function step(n){
   if(++visited>cap){complete=false;return;}
   let d=0;for(let j=1;j<n;++j)d-=c[j]*u[n-j];
   for(const sign of (parity[n]?[1,-1]:[0])){
     const v=((d+n*sign)%p+p)%p;if(piv[n]&&v!==target[n])continue;
     ++counts[n];u[n]=v;c[n]=sign;
     if(n===N){
       const word=Array.from(c.slice(1),z=>z===1?"+":z===-1?"-":"0").join("");
       if(common===null)common=word;
       else {let i=0;while(i<common.length&&word[i]===common[i])++i;common=common.slice(0,i);}
       if(emit)emit(word);
     }else step(n+1);
     if(!complete)return;
   }
 }
 step(1);return {N,counts,visited,complete,common};
}
module.exports={freeOutput};
