"use strict";
const Z=1000000000n,F=1000001n,G=1000000n;
function rootUp(x){let a=0n,b=1n;while(b*b<x)b*=2n;while(b-a>1n){const h=(a+b)/2n;if(h*h<x)a=h;else b=h;}return x===0n?0n:b;}
function exactRows(n,L,cal){
 const w=cal.profile(n);cal.certifyScale(w);const N=BigInt(n),m=n-1,base=Z*N*N;
 const records=[];let greatest=0n,least=0n,sumsq=0n;
 for(let i=0;2*i<n;i++){
  const nums=Array(n).fill(0n);for(let j=0;j<n;j++)if(i!==j)nums[Math.abs(i-j)]+=w[i]*w[j];
  const lows=nums.map(t=>t*G*G/(base*F*F)),highs=nums.map(t=>(t*F*F+base*G*G-1n)/(base*G*G)),mid=lows.map((a,d)=>(a+highs[d])/2n);
  const err=rootUp(BigInt(L)*highs.reduce((a,h,d)=>a+(h-mid[d])**2n,0n));
  function side(sign){let best=null,winning=null;
   function test(k){const g=BigInt(k),ord=Array.from({length:m},(_,d)=>d+1);ord.sort((a,b)=>{const x=sign*(mid[a]-mid[b])+2n*g*BigInt(a-b);return x===0n?a-b:x<0n?-1:1;});
    let score=0n,energy=0;for(let j=1;j<n;j++){const d=ord[j-1],shift=j-d;score+=sign*mid[d]*BigInt(shift);energy+=shift*shift;}
    const upper=score+g*BigInt(L-energy)+err;if(best===null||upper<best){best=upper;winning=k;}return energy;}
   if(test(0)<=L)return {v:best,k:winning};let hi=1;while(test(hi)>L){hi*=2;if(!Number.isSafeInteger(hi))throw Error('price');}
   let lo=0;while(hi-lo>1){const j=Math.floor((lo+hi)/2);if(test(j)>L)lo=j;else hi=j;}return {v:best,k:winning};
  }
  const down=side(-1n),up=side(1n);if(down.v>least)least=down.v;if(up.v>greatest)greatest=up.v;sumsq+=BigInt(2*i===n-1?1:2)*(up.v>down.v?up.v:down.v)**2n;
  records.push([i,String(down.v),String(up.v),down.k,up.k]);
 }
 return {n,L,unit:Number(Z),rowLo:String(Z-least),rowHi:String(Z+greatest),squaredUnits:String(sumsq),records};
}module.exports={exactRows};