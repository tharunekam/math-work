"use strict";
const abs=x=>x<0n?-x:x;function sqrtUp(x){if(x===0n)return 0n;let hi=1n;while(hi*hi<x)hi*=2n;let lo=0n;while(hi-lo>1n){const m=(hi+lo)/2n;if(m*m<x)lo=m;else hi=m;}return hi;}
function bound(intervals,L){const n=intervals.length,mid=intervals.map(([a,b])=>(a+b)/2n),radius=intervals.reduce((s,[a,b],i)=>{const q=abs(a-mid[i]),r=abs(b-mid[i]);return s+(q>r?q:r)**2n;},0n),err=sqrtUp(BigInt(L)*radius);
 function score(sign){let best=null;
  function at(price){const p=BigInt(price),labels=Array.from({length:n-1},(_,j)=>j+1);labels.sort((i,j)=>{const q=sign*(mid[i]-mid[j])+2n*p*BigInt(i-j);return q<0n?-1:q>0n?1:i-j;});
   let val=0n,energy=0;labels.forEach((d,i)=>{const shift=i+1-d;energy+=shift**2;val+=sign*mid[d]*BigInt(shift);});
   const v=val+p*BigInt(L-energy)+err;if(best===null||v<best)best=v;return energy;}
  if(at(0)>L){let a=0,b=1;while(at(b)>L){a=b;b*=2;if(!Number.isSafeInteger(b))throw Error('dual search');}while(b>a+1){const m=Math.floor((a+b)/2);if(at(m)>L)a=m;else b=m;}}return best;
 }return [score(-1n),score(1n)];}
function shell(n,L,cal,lag){const z=lag.slopes(n,cal,true),scalar=bound(z.T,L),rows=Array.from({length:n},(_,i)=>bound(z.D.map(k=>k[i]),L));
 return {L,scalar:scalar.map(String),squaredRowNormUnits:String(rows.reduce((v,[l,h])=>v+(l>h?l:h)**2n,0n))};}
module.exports={bound,shell};