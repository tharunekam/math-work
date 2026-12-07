"use strict";
// Reverse, budget-indexed count. The same table serves every even cap.
function lowCounter(n,cap){
 const N=n-1,full=2**N-1;
 if(!Number.isInteger(n)||n<2||N>31||!Number.isSafeInteger(cap)||cap<0||(2**N)*(cap+1)>Number.MAX_SAFE_INTEGER)throw Error("unsafe dimension");
 const geo=new Map(),memo=new Map();
 function geometry(mask){if(geo.has(mask))return geo.get(mask);let depth=0;for(let u=mask;u;u&=u-1)depth++;
  let j=depth+1,minimum=0;for(let d=1;d<n;d++)if(!(mask&(1<<(d-1))))minimum+=(d-j++)**2;const g={depth,minimum};geo.set(mask,g);return g;}
 function count(mask,left){const {depth,minimum}=geometry(mask);if(left<minimum)return 0n;if(mask===full)return 1n;
  left-=(left-minimum)%2;const key=mask*(cap+1)+left;if(memo.has(key))return memo.get(key);
  let ways=0n;for(let u=full^mask;u;u&=u-1){const bit=u&-u,d=32-Math.clz32(bit),next=left-(d-depth-1)**2;if(next>=0)ways+=count(mask|bit,next);}
  memo.set(key,ways);return ways;}
 function prefix(p,budget=cap){if(!Number.isInteger(budget)||budget<0||budget>cap)throw Error("budget");let mask=0,e=0;
  p.forEach((d,i)=>{if(!Number.isInteger(d)||d<1||d>N||mask&(1<<(d-1)))throw Error("prefix");mask|=1<<(d-1);e+=(d-i-1)**2;});return count(mask,budget-e);}
 return {prefix};}
module.exports={lowCounter};