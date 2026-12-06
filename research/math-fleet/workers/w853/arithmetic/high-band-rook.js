"use strict";
// Coefficient [x^(n-r)] in per(B+x E_d). The r other edges carry
// B(j)=j for j!=2 and B(2)=1. Each of these edges is given one of
// r temporary labels; divide by r! after closing all labels.
function highCoefficientSequence(N,d,r) {
  if(!Number.isInteger(r)||r<0||r>9||!Number.isInteger(N)||N<0||![1,2].includes(d))throw Error("domain");
  const RAD=10, allDone=9;
  // 0 unused, 1..4 row open (age 1, age 2, mature unmarked, mature marked),
  // 5..8 are the corresponding column-open states, 9 completed.
  const states=RAD**r, phase=2*d, lim=1<<(2*d), complete=states-1;
  let factorial=1n;for(let j=2;j<=r;j++)factorial*=BigInt(j);
  let dp=new Map([[0,1n]]);const seq=[r===0?1n:0n],cache=new Map();
  const canonicalCache=new Map();
  function canonical(st){
    if(canonicalCache.has(st))return canonicalCache.get(st);
    const initial=st,digits=[];for(let i=0;i<r;i++){digits.push(st%10);st=Math.floor(st/10);}
    digits.sort((a,b)=>b-a);let ans=0;for(const d of digits)ans=ans*10+d;
    canonicalCache.set(initial,ans);return ans;
  }
  function transitions(key,pos) {
    const ck=key*phase+pos;if(cache.has(ck))return cache.get(ck);
    const mask=Math.floor(key/states),digits=[];let t=key%states;
    for(let a=0;a<r;a++){digits.push(t%RAD);t=Math.floor(t/RAD);}
    const classIndex=pos%d,offset=pos>=d?d:0,rm=1<<(classIndex+offset),cm=1<<(classIndex+d-offset);
    const got=new Map();
    for(let row=-1;row<r;row++)for(let col=-1;col<r;col++){
      if(row>=0&&col===row)continue;
      if(row>=0&&(mask&rm)||col>=0&&(mask&cm))continue;
      const nextMask=mask^(row<0?rm:0)^(col<0?cm:0);
      function advance(a,st,mult) {
        if(a<0){const dest=nextMask*states+canonical(st);got.set(dest,(got.get(dest)||0)+mult);return;}
        const x=digits[a],go=(s,k=1)=>advance(a-1,st*10+s,mult*k);
        if(row===a){if(x===0)go(1);else if(x===5||x===6||x===8)go(9);return;}
        if(col===a){if(x===0)go(5);else if(x===1||x===2||x===4)go(9);return;}
        if(x===0||x===4||x===8||x===9){go(x);return;}
        if(x===1||x===5){go(x+1);return;}
        if(x===2||x===6){go(x+1);go(x+2,3);return;}
        go(x);go(x+1);
      }
      advance(r-1,0,1);
    }
    const out=Array.from(got,([k,v])=>[k,BigInt(v)]);cache.set(ck,out);return out;
  }
  for(let pos=0;pos<N;pos++){
    const next=new Map();
    for(let [key,v] of dp)for(let [dest,count] of transitions(key,pos%phase)){
      next.set(dest,(next.get(dest)||0n)+v*count);
    }
    dp=next;let z=dp.get(complete)||0n;if(z%factorial!==0n)throw Error("label symmetry");
    seq.push(z/factorial);
  }
  return seq;
}
module.exports={highCoefficientSequence};