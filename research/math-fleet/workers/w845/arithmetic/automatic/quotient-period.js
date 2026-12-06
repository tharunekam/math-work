"use strict";
// Independent arithmetic for the first-row periodic search. Divide the
// signed output by its periodic first row and test vanishing logarithmic
// derivative at every site coprime to 210. No secondary raw alphabets.
function quotientPeriod(req){
 const {period:T,phase,S=0,N=139,initial="",cap=100000000,stop=3,p=1000003}=req;
 const a=new Int8Array(N+1),c=new Int8Array(N+1),q=new Float64Array(N+1),u=new Float64Array(N+1),par=new Uint8Array(N+1),test=new Uint8Array(N+1);
 a[0]=c[0]=q[0]=par[0]=1;
 for(let k=1;k<=9;++k)for(let n=k;n<=N;++n)par[n]^=par[n-k];
 for(let n=1;n<=N;++n)test[n]=n%2&&n%3&&n%5&&n%7?1:0;
 const counts=Array(N+1).fill(0),hits=[];let visits=0,complete=true;
 const mod=x=>(x%p+p)%p;
 function rec(n){
   if(++visits>cap){complete=false;return;}
   let fixed=0,log=0;
   for(let i=1;i<n;++i){fixed-=a[i]*q[n-i];log-=q[i]*u[n-i];}
   if(!Number.isSafeInteger(log))throw Error("unsafe modular inner product");
   const forced=n>=S+T?phase*a[n-T]:0,asked=n<=initial.length?(initial[n-1]==="+"?1:-1):0;
   if(forced&&asked&&forced!==asked)return;
   const sign=forced||asked;
   for(let x=sign||-1;x<=(sign||1);x+=2){
     a[n]=x;
     for(let y=par[n]?-1:0;y<=(par[n]?1:0);y+=2){
       c[n]=y;q[n]=mod(y+fixed-x);u[n]=mod(n*q[n]+log);
       if(test[n]&&u[n]!==0)continue;
       ++counts[n];
       if(n===N){
         hits.push([Array.from(a.slice(1),v=>v>0?"+":"-").join(""),Array.from(c.slice(1),v=>v>0?"+":v<0?"-":"0").join("")]);
         if(hits.length>=stop)complete=false;
       }else rec(n+1);
       if(!complete)return;
     }
   }
 }
 rec(1);return {req,visits,counts,hits,complete};
}
module.exports={quotientPeriod};
