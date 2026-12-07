"use strict";
function scanPairBig(j,low,high,limit=50000){
  const m=39936,c=13313,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
  const first=Number((BigInt(low)-BigInt(c)+BigInt(m)-1n)/BigInt(m)),last=Number((BigInt(high)-BigInt(c))/BigInt(m));
  const comp=new Uint8Array(limit+1),pr=[];
  const inverse=(a,p)=>{let u=0,v=1,r=p,s=a%p;while(s){let q=Math.floor(r/s);[r,s]=[s,r-q*s];[u,v]=[v,u-q*v]}if(r!==1)throw Error("bad inverse");return(u%p+p)%p};
  for(let p=2;p<=limit;p++){if(comp[p])continue;for(let k=p*p;k<=limit;k+=p)comp[k]=1;
    if(m%p===0){if(c%p===0||(j*c-1)%p===0)throw Error("constant-factor case");continue}
    const u=inverse(m,p),v=inverse((j*m)%p,p);
    pr.push([p,(p-((c%p)*u)%p)%p,(p-(((j*c-1)%p)*v)%p)%p])
  }
  let tests=0,candidates=[];const chunk=2**20;
  for(let k=first;k<=last;k+=chunk){
    const n=Math.min(chunk,last-k+1),omit=new Uint8Array(n);
    for(const [p,a,b] of pr){const offset=k%p;for(let t=(a-offset+p)%p;t<n;t+=p)omit[t]=1;
      if(a!==b)for(let t=(b-offset+p)%p;t<n;t+=p)omit[t]=1}
    for(let t=0;t<n;t++){if(omit[t])continue;tests++;const r=39936n*BigInt(k+t)+13313n;
      if(C%r===0n)candidates.push([String(r),String(BigInt(j)*r-1n)])
    }
  }
  return {multiplier:j,low:String(low),high:String(high),firstK:first,lastK:last,count:last-first+1,survivors:tests,divisors:candidates,smallPrimePreSieve:limit}
}
module.exports = { scanPairBig };
