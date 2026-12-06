"use strict";
const fs = require("node:fs");
const components = {...require("../../inverse-700/components.json"), ...require("../../inverse-700-completion/components.json")};

function collect() {
  const rows = [], seen = new Set();
  for (let e = 5; e <= 700; e += 2) {
    if (e % 3 === 0) continue;
    for (const value of components[e]) {
      const p = BigInt(value);
      if (p % 24n !== 1n || BigInt(e) % p === 0n) continue;
      if (seen.has(value)) throw Error("repeated prime requires a prime-power enumeration");
      if (powerMod(3n, BigInt(e), p) !== 1n) throw Error("component order mismatch");
      for (let d = 1; d < e; d++) if (e % d === 0 && powerMod(3n, BigInt(d), p) === 1n) throw Error("imprimitive factor");
      seen.add(value); rows.push({p,e});
    }
  }
  return rows.sort((a,b) => b.e-a.e || (a.p<b.p?-1:1));
}
function powerMod(a,e,m) {
  let r=1n;
  while(e){if(e%2n)r=r*a%m;a=a*a%m;e/=2n;}
  return r;
}
function fourthRoot(x) {
  let y=1n<<BigInt(Math.ceil(x.toString(2).length/4));
  while(true){const t=(3n*y+x/(y*y*y))/4n;if(t>=y)return y;y=t;}
}
function search() {
  const rows=collect(), n=rows.length, orders=[...new Set(rows.map(x=>x.e))];
  const mod={},inv={};
  let bucketOrder=0,buckets;
  for(const e of orders){
    const v=rows.map(r=>Number(r.p%BigInt(e)));mod[e]=v;
    const inverse=Array(e).fill(-1);
    for(let a=1;a<e;a++)for(let b=1;b<e;b++)if(2*a*b%e===1){inverse[a]=b;break;}
    inv[e]=inverse;

  }
  const counts=Array(6).fill(0), examples=[], passing=[], digest=require("node:crypto").createHash("sha256");
  const pair=[0,0], prefix=[];
  function accept(ids){
    const primes=ids.map(i=>rows[i].p), M=primes.reduce((a,b)=>a*b,1n), N=2n*M;
    if(ids.some(i=>(N-1n)%BigInt(rows[i].e)!==0n))throw Error("residue sieve");
    if(powerMod(3n,N-1n,N)!==1n)throw Error("failed full Fermat replay");
    const root=fourthRoot(N-1n);if(root**4n>N-1n||(root+1n)**4n<=N-1n)throw Error("fourth root");
    passing.push({primeFactors:primes.map(String),orders:ids.map(i=>rows[i].e),floorFourthRoot:String(root)});
    counts[ids.length]++;digest.update(ids.length+" "+String(N)+"\n");
    if(root**4n===N-1n)examples.push({k:String(root),factors:primes.map(String)});
  }
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const es=[rows[i].e,rows[j].e];
    if(es.every(e=>2*mod[e][i]*mod[e][j]%e===1))accept([i,j]);
  }
  function finish(){
    const e=rows[prefix[0]].e;
    let product=1;for(const a of prefix)product=product*mod[e][a]%e;
    const residue=inv[e][product];if(residue<0)return;
    if(bucketOrder!==e){
      bucketOrder=e;buckets=Array.from({length:e},()=>[]);
      const v=mod[e];
      for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)buckets[v[i]*v[j]%e].push(i*n+j);
    }
    const seq=buckets[residue],last=prefix[prefix.length-1];
    for(const key of seq){
      const i=Math.floor(key/n),j=key%n;if(i<=last)continue;
      pair[0]=i;pair[1]=j;
      let ok=true;
      for(const idx of [...prefix.slice(1),i,j]){
        const t=rows[idx].e;if(t===e)continue;
        const v=mod[t];let c=2*v[i]*v[j]%t;
        for(const a of prefix)c=c*v[a]%t;
        if(c!==1){ok=false;break;}
      }
      if(ok)accept(prefix.concat(pair));
    }
  }
  function extend(after){
    for(let i=after;i<n-2;i++){prefix.push(i);finish();if(prefix.length<3)extend(i+1);prefix.pop();}
  }
  extend(0);
  return {orderBound:700,eligiblePrimeFactors:n,eligibleOrders:orders.length,maximumOddPrimeFactors:5,fermatPassesByOddFactorCount:counts,fermatModuliDigest:digest.digest("hex"),passing,fourthPowerWitnesses:examples,originalRootVerdict:null};
}
module.exports={collect,search};
if(require.main===module)console.log(JSON.stringify(search(),null,2));
