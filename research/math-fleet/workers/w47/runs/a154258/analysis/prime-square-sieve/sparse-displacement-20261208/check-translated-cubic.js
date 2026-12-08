"use strict";
function checkCubic() {
 const limit=130000, sieve=new Uint8Array(limit+1).fill(1);for(let d=2;d*d<=limit;d++)if(sieve[d])for(let k=d*d;k<=limit;k+=d)sieve[k]=0;
 const cases=[],shifts=[-3,-2,-1,1,2,3]; let total=0,doubleTests=0,sampledTests=0;
 for(let h of shifts){
  let chosen=0;
  for(let q=7001;q<=limit&&chosen<2;q+=2){
   if(!sieve[q]||q%6!==1||![1,4].includes(q%5))continue;
   const mod=x=>(x%q+q)%q,mul=(x,y)=>x*y%q;
   const pow=(x,n)=>{let v=1;for(;n;n=Math.floor(n/2),x=mul(x,x))if(n%2)v=mul(v,x);return v};
   const sqrt=new Int32Array(q).fill(-1);for(let t=0;t<q;t++)sqrt[mul(t,t)]=t;
   const d=sqrt[5];let selected=null;
   for(const delta of [d,q-d]){
     const alpha=mul(mod(1+delta),(q+1)/2);
     if(sqrt[alpha]<0)continue;
     const A=pow(alpha,modExp(h,q-1)),invA=pow(A,q-2),invDelta=pow(delta,q-2),c=mul(mod(A-1),invDelta);
     if(!c||sqrt[c]<0||mod((h%2?-1:1)*invA-1)===0)continue;
     const step=pow(alpha,6);let t=step,H=1;while(t!==1){t=mul(t,step);H++}
     if(H<=12*Math.sqrt(q)+10)continue;
     selected={q,delta,alpha,A,invA,invDelta,c,step,H};break;
   }
   if(!selected)continue;
   const {delta,alpha,A,invA,invDelta,c,step,H}=selected;
   const T=6*H,f=[0,1];
   for(let k=2;k<=2*T+8;k++)f.push(mod(f[k-1]+f[k-2]));
   if(f[T]!==0||f[T+1]!==1)throw Error("period");
   let degenerate=0,regular=0,minFrac=1,checked=0;const repeated=[];
   for(let z=0;z<6;z++){
    const e=z%2?-1:1,v=mul(mod(-e*((h%2?-1:1)*invA-1)),invDelta),cv4=mul(4*c%q,v);
    let middle=new Set([0,1,2,13,mod(3*alpha+1)]);
    if(sqrt[cv4]>=0){middle.add(sqrt[cv4]);middle.add(mod(-sqrt[cv4]));}
    for(let C of middle){
      const double=mul(C,C)===cv4;let squares=0,zeros=0,t=pow(alpha,z);
      for(let l=0;l<H;l++,t=mul(t,step)){
       const k=T+z+6*l,dx=mod(C+f[k+h]-f[k]);
       const lhs=mul(mul(t,t),dx),rhs=mul(t,mod(mul(c,mul(t,t))+mul(C,t)+v));
       if(lhs!==rhs||!t||sqrt[t]===-1)throw Error("identity");
       if(!dx)zeros++;else if(sqrt[dx]>=0)squares++;
       if(double&&dx&&sqrt[dx]<0)throw Error("double-root nonsquare");
      }
      if(3*squares<H)throw Error("unexpected small square density");
      if(double){if(zeros>1)throw Error("too many repeated roots");degenerate++;repeated.push([z,C,zeros]);}else regular++;
      minFrac=Math.min(minFrac,squares/H);checked+=H;
    }
   }
   if(!degenerate)continue;
   chosen++;total+=checked;doubleTests+=degenerate;sampledTests+=regular;
   cases.push({q,h,alpha,delta_u:delta,c,conditional_period:H,degenerate_cosets:degenerate,sampled_regular_cosets:regular,tested_index_values:checked,minimum_square_fraction:minFrac,repeated});
  }
  if(chosen<2)throw Error("not enough usable primes for "+h);
 }
 function modExp(h,n){return(h%n+n)%n}
 return {test:"Exact integer comparison against direct Fibonacci recurrence on every index in each selected conditional period. All double-root shifts and five regular control shifts per coset were considered.",groups:cases.length,double_root_cosets:doubleTests,regular_control_cosets:sampledTests,index_comparisons:total,cases,exit:0}
}
console.log(JSON.stringify(checkCubic(),null,2));
