"use strict";
function lowCounter(n,cap){
 const N=n-1;
 if(!Number.isInteger(n)||n<2||N>31||!Number.isSafeInteger(cap)||cap<0||(2**N)*(cap+1)>Number.MAX_SAFE_INTEGER)throw Error("unsafe dimension");
 const full=2**N-1,states=new Map(),floorByMask=new Map();
 function floor(mask){
  let q=floorByMask.get(mask);if(q)return q;let k=0;
  for(let used=mask;used;used&=used-1)k++;
  let label=k+1,minimum=0;
  for(let d=1;d<n;d++)if(!(mask&(1<<(d-1))))minimum+=(d-label++)**2;
  q={k,minimum};floorByMask.set(mask,q);return q;
 }
 function count(mask,remaining){
  const {k,minimum}=floor(mask);if(remaining<minimum)return 0n;if(mask===full)return 1n;
  remaining-=(remaining-minimum)%2;const key=mask*(cap+1)+remaining;
  const known=states.get(key);if(known!==undefined)return known;
  let ways=0n;for(let bits=full^mask;bits;bits&=bits-1){const bit=bits&-bits,d=32-Math.clz32(bit);
   const next=remaining-(d-k-1)**2;if(next>=0)ways+=count(mask|bit,next);}
  states.set(key,ways);return ways;
 }
 function prefix(p){let mask=0,energy=0;for(let i=0;i<p.length;i++){const d=p[i];if(!Number.isInteger(d)||d<1||d>N||mask&(1<<(d-1)))throw Error("invalid prefix");
  mask|=1<<(d-1);energy+=(d-i-1)**2;}return count(mask,cap-energy);}
 return {prefix,states:()=>states.size};
}
module.exports={lowCounter};
