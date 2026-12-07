"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
function scanUnknownRootPair(j,low,high,limit=50000){
  const m=39936,c=13313,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
  const first=Math.ceil((low-c)/m),last=Math.floor((high-c)/m);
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
    for(let t=0;t<n;t++){if(omit[t])continue;tests++;const r=m*(k+t)+c;
      if(!Number.isSafeInteger(r)||!Number.isSafeInteger(j*r-1))throw Error("range");
      if(C%BigInt(r)===0n)candidates.push([r,j*r-1])
    }
  }
  return {multiplier:j,low,high,firstK:first,lastK:last,count:last-first+1,survivors:tests,divisors:candidates,smallPrimePreSieve:limit}
}
const expected = JSON.parse(fs.readFileSync(path.join(__dirname, "rank-six-symbolic-pairs.json"), "utf8"));
for (const j of [4,16,64]) {
  const ranges = expected.filter(row => row.multiplier === j);
  assert.equal(ranges[0].low, 2**43+1);
  assert.equal(ranges.at(-1).high, 2**50 / j);
  for (const [i, row] of ranges.entries()) {
    if (i) assert.equal(ranges[i-1].high+1, row.low);
    const result = scanUnknownRootPair(j, row.low, row.high, row.smallPrimePreSieve);
    assert.deepEqual(result, row);
    console.log(j, row.firstK, row.lastK, row.survivors, row.divisors);
  }
}
