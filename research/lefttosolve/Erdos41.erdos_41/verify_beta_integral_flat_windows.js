"use strict";
// Node 18+. Certified fixed-point enclosure for beta(1/3,1/3) through a
// positive series with a geometric tail, plus exact integer signed-window tests.
const D=10n**28n;
function demand(p,m){if(!p)throw Error(m);}
function ceilDiv(x,y){return (x+y-1n)/y;}
function bounds(){
  let left=D,right=2n*D;
  while(right-left>1n){const mid=(left+right)/2n;if(mid**3n<4n*D**3n)left=mid;else right=mid;}
  let lo=D,hi=D,sl=lo,su=hi;
  for(let k=0n;k<120n;++k){
    const num=(3n*k+2n)*(3n*k+1n),den=6n*(k+1n)*(3n*k+4n);
    demand(2n*num<den,"at least geometric decay");
    lo=lo*num/den;hi=ceilDiv(hi*num,den);sl+=lo;su+=hi;
  }
  // All omitted terms after the last are bounded by that last term.
  const bl=3n*left*sl/D,bu=ceilDiv(3n*right*(su+hi),D);
  const cl=54n*D*D/bu,cu=ceilDiv(54n*D*D,bl);
  const fmt=x=>{const a=x.toString().padStart(29,"0");return a.slice(0,-28)+"."+a.slice(-28);};
  demand(cu-cl<10000n,"reliable numerical enclosure");
  return {betaLower:fmt(bl),betaUpper:fmt(bu),constantLower:fmt(cl),constantUpper:fmt(cu),seriesTerms:121};
}
function proper(A){const s=new Set();for(let i=0;i<A.length;++i)for(let j=i;j<A.length;++j)for(let k=j;k<A.length;++k){
  const t=A[i]+A[j]+A[k];if(s.has(t))return false;s.add(t);
}return true;}
function tests(){
  let rows=0,windows=0,shellPairs=0,triples=0;
  for(let mask=0;mask<4096;++mask){
    const A=Array.from({length:12},(_,i)=>2*(i+1)).filter((_,i)=>mask&(1<<i));
    if(!proper(A))continue;++rows;
    for(const T of [1,2,3,4,5,6,7]){
      const counts=new Map(),tripletKeys=new Set();
      for(let R=1;R<=64;R*=2)for(const a of A)for(const b of A){
        const v=a+b;
        if(v<R||v>=2*R||Math.min(a,b)<=T)continue;++shellPairs;
        for(const e of A)if(e>v-T&&e<=v){
          demand(e>Math.max(a,b),"proper by size");
          const key=[a,b,e].join(","), value=v-e;demand(!tripletKeys.has(key),"dyadic ranges disjoint");tripletKeys.add(key);
          counts.set(value,1+(counts.get(value)||0));++triples;
        }
      }
      demand([...counts.values()].every(n=>n<=2)&&tripletKeys.size<=2*T,"common fixed interval");++windows;
    }
  }
  return {rows,windows,shellPairs,properTriples:triples};
}
function run(){return {certifiedIntegral:bounds(),finitePacking:tests()};}
console.log(JSON.stringify(run(),null,2));
