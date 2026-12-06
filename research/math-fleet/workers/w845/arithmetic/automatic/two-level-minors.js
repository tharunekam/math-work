'use strict';
const {ordinary}=require('./floor-lift.js');
// SIMD over integer bit lanes. The upper half of each lane is temporary scratch.
// A+B has no cross-lane carry, and a guard bit selects exactly the entries >=p.
function prefixRank(g,p=11,goal=1036,shift=0) {
 if(![3,5,7,11,13,17,19,23,29,31].includes(p))throw Error('small prime required');
 const {parity,period:T}=ordinary();if(T%g)throw Error('g must divide the period');
 const L=T/g,w=Math.ceil(Math.log2(p))+1,W=BigInt(w),guard=2**(w-1);
 const lane=(1n<<W)-1n, ones=((1n<<BigInt(L*w))-1n)/lane, high=BigInt(guard)*ones;
 const threshold=BigInt(guard-p)*ones, nonzeroBias=BigInt(guard-1)*ones;
 const pBig=BigInt(p),G=BigInt(w-1),bits=Array.from({length:w-1},(_,i)=>1n<<BigInt(i));
 function add(a,b){const s=a+b;return s-pBig*(((s+threshold)&high)>>G);}
 const inverse=[0];for(let a=1;a<p;a++){let t=1;while((t*a)%p!==1)t++;inverse[a]=t;}
 const cyclic=[];
 for(let c=0;c<g;c++){let x=0n;for(let n=L-1;n>=0;n--)x=(x<<W)+BigInt((parity[g*n+c]-(shift?parity[(g*(n+shift)+c)%T]:0)+p)%p);cyclic.push(x);}
 const basis=new Map(),independent=[],columns=[];
 for(let j=0;j<T;j++) {
   const r=j%g;let x=cyclic[r];
   cyclic[r]=(x>>W)|((x&lane)<<BigInt((L-1)*w));
   while(x){
     const nz=(x+nonzeroBias)&high,low=(nz&-nz)>>G;
     let c=0;for(let t=0;t<bits.length;t++)if(x&(low<<BigInt(t)))c+=2**t;
     const known=basis.get(low);
     if(known){x=add(x,known[p-c]);continue;}
     const multiples=[0n];for(let i=1;i<p;i++)multiples[i]=add(multiples[i-1],x);
     basis.set(low,Array.from({length:p},(_,i)=>multiples[(i*inverse[c])%p]));
     independent.push(j);columns.push((low.toString(2).length-1)/w);break;
   }
   if(basis.size===goal)return {g,p,shift,rank:basis.size,prefix:j+1,independent,columns};
 }
 return {g,p,shift,rank:basis.size,prefix:T,independent,columns};
}
module.exports={prefixRank};
