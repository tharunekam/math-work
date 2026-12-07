"use strict";
function buildPrices(runtime,core,union,calibrate){
 const n=51,N=BigInt(n),K=96,Q=1_000_000n,Z=1_000_000_000n,S=100_000n;
 const g=runtime({sources:union.sources,data:{}}).get('conditional-assignment').build(n,K,[]);
 const {w2,w3}=runtime(core).get('energy-costs-capacity').pricesForVariance(n,K);
 const A=calibrate.profile(n);calibrate.certifyScale(A);
 const F=Q+1n,floor=(a,b)=>a<0n?-((-a+b-1n)/b):a/b,ceil=(a,b)=>-floor(-a,b);
 function optimise(cost,dir){
   const budget=cost.reduce((s,r)=>s+Math.max(...r.map(Math.abs)),0);
   if(!Number.isSafeInteger(budget))throw Error('unsafe path sum');
   let previous=[0];
   for(let d=1;d<n;d++){
     const {off,edges,count}=g.layers[d-1],next=new Float64Array(count).fill(Infinity);
     for(let i=0;i<previous.length;i++)for(let j=off[i];j<off[i+1];j++){
       const p=edges[j],v=p%n,k=(p-v)/n;
       next[k]=Math.min(next[k],previous[i]+dir*cost[d][v]);
     }
     previous=next;
   }
   const ans=Array(K+1).fill(null);for(let i=0;i<previous.length;i++)ans[g.terminal[i]]=dir*previous[i];
   return ans;
 }
 const empty=()=>Array.from({length:n},()=>Array(n).fill(0)),shifts=[-256,-128,-64,-32,-16,-8,-4,-2,-1,0,1,2,4,8,16,32,64,128,256];
 const tiers=[[940,1025],[950,1020],[955,1017],[960,1015],[965,1012],[970,1011],[975,1010]],results=[];
 for(const [low,high] of tiers){
   const cubic=Array.from({length:5},empty),L2=[],H2=[],constants=Array(5).fill(0),cells=[];
   for(let i=0;i<n;i++){
     const lowerSq=empty(),upperSq=empty();
     const median=A.map((x,j)=>Math.abs(1-Number(x*A[i])/1e18*Math.abs(i-j)/n)).sort((a,b)=>a-b)[25];
     const proposals=[0n,350n,450n,550n,BigInt(Math.round(1000*median))];
     for(let j=0;j<n;j++){
       const d=Math.abs(i-j);
       if(!d){for(let u=0;u<5;u++)constants[u]+=Number(S-3n*proposals[u]**2n*S/Q);continue;}
       const lower=A[i]*A[j]*Q**2n*BigInt(low*low)*S,upper=A[i]*A[j]*F**2n*BigInt(high*high)*S;
       for(let v=Math.max(1,d-9);v<=Math.min(n-1,d+9);v++){
         const l=S-ceil(upper*BigInt(v),Z**2n*Q**3n*N),h=S-floor(lower*BigInt(v),Z**2n*F**2n*Q*N);
         const l2=l*l,h2=h*h;
         upperSq[d][v]+=Number(ceil(l2>h2?l2:h2,S));
         lowerSq[d][v]+=Number(floor(l<=0n&&h>=0n?0n:l2<h2?l2:h2,S));
         for(let u=0;u<5;u++){
           const c=proposals[u]*(S/1000n),fn=x=>x**3n-3n*c*c*x;
           let best=fn(l)>fn(h)?fn(l):fn(h);
           if(l<=-c&&-c<=h&&fn(-c)>best)best=fn(-c);
           cubic[u][d][v]+=Number(ceil(best,S*S));
         }
       }
     }
     if(2*i<n){L2[i]=optimise(lowerSq,1).map(x=>x===null?null:x+Number(S));H2[i]=optimise(upperSq,-1).map(x=>x===null?null:x+Number(S));}
   }
   for(let u=0;u<5;u++){
     const prices=shifts.map(t=>optimise(cubic[u].map((row,d)=>row.map((v,j)=>1000*v-t*Number((t>=0?w2:w3)[d])*(j-d)**2)),-1));
     cells.push({constant:constants[u],prices});
   }
   results.push({low,high,L2,H2,cells});
 }
 return {n,limit:K,unit:Number(S),shifts,results};
}
module.exports={buildPrices};
if(require.main===module){
 const data=buildPrices(require('./cell-runtime').runtime,require('./assignment-and-scalars.json'),require('./prefix-inputs.json'),require('./scale-for-moment-bounds'));
 require('node:assert/strict').deepEqual(data,require('./small-moment-prices.json'));console.log('all lower/upper row and signed cubic prices match');
}