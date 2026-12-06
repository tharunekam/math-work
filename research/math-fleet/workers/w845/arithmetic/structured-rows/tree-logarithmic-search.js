'use strict';
// Each factor is a signed polynomial with constant +1, weight k and len
// coefficients: 1+a1 X^k+...+a[len-1] X^(k(len-1)).
function search(factors,N,budget=1000000,options={}){
 factors=factors.filter(([w,len])=>len>1&&w<=N);
 const rr=factors.length, a=factors.map(([k])=>Array(1+Math.floor(N/k)).fill(0)),
   l=factors.map(([k])=>Array(1+Math.floor(N/k)).fill(0n));
 for(const x of a)x[0]=1;
 const active=Array.from({length:N+1},()=>[]);
 factors.forEach(([k,len],i)=>{for(let n=k;n<=N;n+=k)active[n].push([i,n/k,k,n/k<len]);});
 const y=Array(N+1).fill(0n),log=Array(N+1).fill(0n);y[0]=1n;
 let nodes=0,best=0,closed=true,count=0,witness=null,longest=null;
 const counts=Array(N+1).fill(0);
 function go(n){
   if(n>N){count++;witness=a.map((r,i)=>r.slice(0,Math.min(r.length,factors[i][1])));return;}
   if(nodes>=budget){closed=false;return;}nodes++;
   const col=active[n],free=col.filter(q=>q[3]);let previous=0n;
   for(let j=1;j<n;j++)previous+=log[j]*y[n-j];
   let fixed=0n;
   const offsets=col.map(([i,t,k])=>{
     let v=0n;for(let u=1;u<t;u++){const sign=a[i][u];if(sign===1)v-=l[i][t-u];if(sign===-1)v+=l[i][t-u];}
     fixed+=BigInt(k)*v;return v;
   });
   const numerator=previous+fixed;if(numerator%BigInt(n))throw Error('nonintegral fixed coefficient');
   const drift=numerator/BigInt(n);
   if(drift>BigInt(free.length+1)||drift< -BigInt(free.length+1))return;
   for(let mask=0;mask<(1<<free.length);mask++){
     let total=0;for(let z=0;z<free.length;z++){
       const [i,t]=free[z],w=1-2*((mask>>z)&1);a[i][t]=w;total+=w;
     }
     const value=drift+BigInt(total);if(value < -1n||value>1n)continue;
     if(n===1&&options.normalize!==false&&value===-1n)continue;
     col.forEach(([i,t],z)=>{l[i][t]=offsets[z]+BigInt(t*a[i][t]);});
     log[n]=fixed+BigInt(n*total);y[n]=value;counts[n]++;
     if(n>best){best=n;if(options.capture)longest=a.map((v,i)=>v.slice(0,Math.min(factors[i][1],1+Math.floor(n/factors[i][0]))));}
     go(n+1);if(!closed||count&&!options.all)return;
   }
 }
 go(1);return {N,best,nodes,complete:closed,count,witness,longest,counts};
}
module.exports={search};
