"use strict";
function recoverStep(n,cm,orders,rho){
 const primeList=cm.primeList(55000);
 const seen=new Set(),res=[];
 for(const [D,K] of [[2000,16],[6500,25],[15000,38]]){
   const ds=cm.discriminants(D,K).filter(d=>!seen.has(d));for(const d of ds)seen.add(d);
   const input=orders(n,ds,primeList),tries=[];
   for(const r of input){
     if(r.prp){tries.push(r);continue;}
     const v=BigInt(r.q);
     for(const cap of [3000,14000,55000]){
       const g=rho(v,1,cap);if(!g)continue;
       for(const q of [v/g,g]){
         if(q<n&&(q-1n)**2n>4n*n&&cm.probable(q))tries.push({...r,q:String(q),extra_factor:String(v/q)});
       }break;
     }
   }
   for(const t of tries.sort((a,b)=>a.q.length-b.q.length||a.D-b.D)){
     const link=cm.ellipticLink({...t,N:String(n)},cm.hilbertPoly(t.D));
     if(link){res.push(link);if(res.length>=3)return res;}
   }
   if(res.length)return res;
 }
 return res;
}
module.exports={recoverStep};
