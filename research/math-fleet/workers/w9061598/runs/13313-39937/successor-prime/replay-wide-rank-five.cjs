"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {makeWideTail,lowerForPrefix}=require("./wide-fixed-rank-tail.cjs");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
function scanUnknownRootPair(j,low,high,limit=50000){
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
    for(let t=0;t<n;t++){if(omit[t])continue;tests++;const r=m*(k+t)+c;
      if(!Number.isSafeInteger(r))throw Error("range");
      if(C%BigInt(r)===0n)candidates.push([r,String(BigInt(j)*BigInt(r)-1n)])
    }
  }
  return {multiplier:j,low,high,firstK:first,lastK:last,count:last-first+1,survivors:tests,divisors:candidates,smallPrimePreSieve:limit}
}
const data=read("wide-tail-2p52.json"),old=read("rank-five-2p50.json");
const mode=require.main===module?(process.argv[2]||"all"):"";
if(mode==="all"||mode==="sieve"){
 let previous=2**48,indices=0,survivors=0;
 for(const row of data.blocks){assert.equal(row.multiplier,4);assert.equal(row.low,previous+1);
   const actual=scanUnknownRootPair(4,row.low,row.high,row.smallPrimePreSieve);
   assert.deepEqual(actual,row);indices+=row.count;survivors+=row.survivors;previous=row.high;}
 assert.equal(previous,2**50);assert.equal(indices,data.indices);assert.equal(survivors,data.actualDivisions);
 console.log(indices,survivors,"no residual prime pairs");
}
if(mode==="all"||mode==="forest"){
 const model=makeWideTail({rank:5,minRRoot:2**52}),start=2n**50n-1n,cutoff=2n**51n-1n;
 const rows=old.fifteen.boundary.map((row,i)=>{
   const lower=lowerForPrefix(row,5),upper=model.bound(row,cutoff).upper,next=[];
   assert.ok(upper<lower);
   for(const q of model.candidates(row,start,cutoff-1n)){if(model.bound(row,q).upper<lower)break;next.push(String(q))}
   return {i,lower:String(lower),upper:String(upper),next};
 });
 assert.deepEqual(rows,data.rankFiveBoundary);
 console.log("All rank-five configurations require fifteen additional simple primes below 2^51.");
}

module.exports = { scanUnknownRootPair };
