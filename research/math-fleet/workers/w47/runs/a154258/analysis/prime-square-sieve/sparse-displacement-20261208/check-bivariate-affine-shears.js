"use strict";
function replayMixed() {
 const maps=[[[1,1,0],[1,0,1]],[[0,1,1],[1,1,0]],[[2,-1,0],[-1,2,2]],[[1,0,0],[0,1,0]],[[0,0,2],[0,0,3]],[[2,2,1],[1,1,1]]];
 const cases=[];let checks=0,identities=0,zrows=0,tableId=0;
 for(const q of [241,401,601,809,1009,1201,1601]){
   let prime=true;for(let n=2;n*n<=q;n++)if(q%n===0)prime=false;if(!prime)continue;
   const mod=x=>(x%q+q)%q,mul=(a,b)=>a*b%q,pow=(a,e)=>{if(e<0){e=(e%(q-1)+(q-1))%(q-1)}let z=1;for(;e;e=Math.floor(e/2),a=mul(a,a))if(e%2)z=mul(z,a);return z};
   const sq=new Int32Array(q).fill(-1);for(let t=0;t<q;t++)sq[mul(t,t)]=t;if(sq[5]<0)continue;
   const delta=sq[5],alpha=mul(mod(1+delta),(q+1)/2),div=pow(delta,q-2);if(sq[alpha]<0)continue;
   const unit=mul(alpha,alpha);let H=1;for(let t=unit;t!==1;t=mul(t,unit))H++;if(H>230||H<15)continue;
   const T=2*H, fib=[0,1];for(let k=2;k<=T+1;k++)fib.push(mod(fib[k-1]+fib[k-2]));if(fib[T]!==0||fib[T+1]!==1)throw Error("period");const F=n=>fib[(n%T+T)%T];
   const ops={add:(P,Q)=>[...P,...Q],neg:P=>P.map(([a,b,c])=>[a,b,mod(-c)]),times:(P,Q)=>P.flatMap(([a,b,c])=>Q.map(([d,e,f])=>[a+d,b+e,mul(c,f)]))};
   for(let idx=0;idx<maps.length;idx++)for(const A of [0,1])for(const B of [0,1]){
     const lin=([a,b,c])=>[[a,b,mul(pow(alpha,c),div)],[-a,-b,mod(-((a*A+b*B+c)%2===0?1:-1)*mul(pow(alpha,-c),div))]];
     const [altS,altT]=maps[idx],p=lin(altS),t=lin(altT),iP=lin([1,0,0]),jP=lin([0,1,0]);
     const accum=new Map();for(const [a,b,c] of [...p,...ops.times(t,t),...ops.neg(iP),...ops.neg(ops.times(jP,jP))]){let k=a+","+b;accum.set(k,mod((accum.get(k)||0)+c))}
     let terms=[...accum].filter(([,c])=>c).map(([k,c])=>[...k.split(",").map(Number),c]);let h=0;while(new Set(terms.map(([a,b])=>a+h*b)).size!==terms.length)h++;
     terms.sort((p,q)=>(p[0]+h*p[1])-(q[0]+h*q[1]));
     if(terms.length&&sq[terms.at(-1)[2]]<0)continue;
     const x0=pow(alpha,A),y0=pow(alpha,B),z0=mul(y0,pow(x0,-h)),xt=Array.from({length:H},(_,k)=>mul(x0,pow(unit,k)));
     const pre=terms.map(([a,b])=>xt.map(x=>pow(x,a+h*b)));let minCount=H,maxZeros=0;
     for(let w=0;w<H;w++){
       const z=mul(z0,pow(unit,w)),co=terms.map(([,b,c])=>mul(c,pow(z,b)));let squares=0,zeros=0;const seen=new Set();
       for(let k=0;k<H;k++){const v=(w+h*k)%H;if(seen.has(k+","+v))throw Error("duplicate pair");seen.add(k+","+v);const i=A+2*k,j=B+2*v;
         const S=F(altS[0]*i+altS[1]*j+altS[2]),R=F(altT[0]*i+altT[1]*j+altT[2]);
         const direct=mod(S+mul(R,R)-F(i)-mul(F(j),F(j)));
         const pred=mod(co.reduce((sum,c,l)=>sum+mul(c,pre[l][k]),0));
         if(pred!==direct)throw Error("incorrect sheared polynomial");
         if(!pred)zeros++;else if(sq[pred]>=0)squares++;
       }
       minCount=Math.min(minCount,squares);maxZeros=Math.max(maxZeros,zeros);
     }
     if(!terms.length)identities++;
     cases.push({q,transform:idx,parities:[A,B],subgroup:H,shear:h,support:terms.length,minimum_squares_per_fiber:minCount,maximum_zeros_per_fiber:maxZeros});
     checks+=H*H;zrows+=H;tableId++;
   }
 }
 if(checks===0||identities===0)throw Error("empty test");
 return {transformations:maps,complete_product_tables:tableId,identity_tables:identities,complete_shear_fibers:zrows,exact_original_evaluations:checks,cases,exit:0};
}
console.log(JSON.stringify(replayMixed(),null,2));
