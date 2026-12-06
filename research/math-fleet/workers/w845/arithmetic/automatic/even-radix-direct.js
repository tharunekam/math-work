'use strict';
// Independent check using direct polynomial multiplication at every node.
function direct(base,N){
 const signs=Array.from({length:9},(_,i)=>Array(base).fill(1));
 const tab=Array.from({length:9},(_,i)=>Array(1+Math.floor(N/(i+1))).fill(1));
 let visits=0,best=0;const counts=Array(N+1).fill(0);
 function run(n){
   if(n>N)return;visits++;
   const free=[];
   for(let k=1;k<=9;k++)if(n%k===0){
     const j=n/k;if(j<base){tab[k-1][j]=0;free.push([k,j]);}
     else tab[k-1][j]=signs[k-1][j%base]*tab[k-1][Math.floor(j/base)];
   }
   let p=Array(n+1).fill(0);p[0]=1;
   for(let k=1;k<=9;k++){
     const q=Array(n+1).fill(0);
     for(let j=0;j*k<=n;j++)for(let h=j*k;h<=n;h++)q[h]+=p[h-j*k]*tab[k-1][j];
     p=q;
   }
   for(let mask=0;mask<2**free.length;mask++){
     let c=p[n];free.forEach(([k,j],i)=>{
       const v=1-2*((mask>>i)&1);signs[k-1][j]=tab[k-1][j]=v;c+=v;
     });
     if(Math.abs(c)>1)continue;counts[n]++;best=Math.max(best,n);run(n+1);
   }
 }
 run(1);return {base,N,best,visits,counts};
}
module.exports={direct};
