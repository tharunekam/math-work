"use strict";
const modulus = 142364432578830n;
const residue = 7911893604056n;
const limit = (1n << 64n)-1n;
const last = Number((limit-residue)/modulus);
const bases = [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n];
const small = [41n,43n,47n,53n,59n,61n,67n,71n,73n,79n,83n,89n,97n,101n,103n,107n,109n,113n,127n,131n];
function power(a,e,n) {
  let x=1n;
  while(e>0n) {
    if(e&1n) x=(x*a)%n;
    e >>= 1n;
    if(e>0n) a=(a*a)%n;
  }
  return x;
}
function prime(n) {
  if(n<2n || n>limit) return false;
  for(const p of bases) if(n%p===0n) return n===p;
  for(const p of small) if(n%p===0n) return n===p;
  let d=n-1n, s=0;
  while(!(d&1n)) {d >>= 1n; ++s;}
  for(const a of bases) {
    let x=power(a,d,n);
    if(x===1n || x===n-1n) continue;
    let pass=false;
    for(let j=1;j<s;++j) {
      x=(x*x)%n;
      if(x===n-1n) {pass=true;break;}
    }
    if(!pass) return false;
  }
  return true;
}
function gcd(a,b) {
  while(b!==0n) {const t=a%b; a=b; b=t;}
  return a<0n?-a:a;
}
function rows() {
  const f=[0n,1n];
  while(f[f.length-1]<=limit) f.push(f[f.length-1]+f[f.length-2]);
  const out=[];
  for(let s=2;s<f.length;++s) for(let t=2;t<f.length;++t) {
    const z=f[s]+f[t]*f[t];
    if(z+3n>limit || !(f[s]&1n || f[t]&1n) || !(z&1n)) continue;
    if(gcd(residue-z,modulus)!==1n) continue;
    out.push({s,t,z});
  }
  return out.sort((a,b)=>a.z===b.z?(a.s-b.s || a.t-b.t):a.z<b.z?-1:1);
}
function search(lo,hi) {
  if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<0||hi>last||lo>hi)
    throw Error("invalid index interval");
  const table=rows(), proofs=[];
  let maxRank=0;
  for(let k=lo;k<=hi;++k) {
    const n=residue+modulus*BigInt(k), ss=[],tt=[],zs=[];
    for(let j=0;j<table.length && zs.length<4;++j) {
      const {s,t,z}=table[j];
      if(z+3n>n) break;
      if(ss.includes(s)||tt.includes(t)||zs.includes(z)) continue;
      if(prime(n-z)) {
        ss.push(s);tt.push(t);zs.push(z);maxRank=Math.max(maxRank,j);
      }
    }
    if(zs.length!==4) throw Error("incomplete greedy search at index "+k);
    for(let i=0;i<4;++i) proofs.push(ss[i],tt[i]);
  }
  return {lo,hi,count:hi-lo+1,tableSize:table.length,maxRank,witnesses:bytes64(proofs)};
}
function bytes64(xs) {
  const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  let s="";
  for(let i=0;i<xs.length;i+=3) {
    const n=xs[i]*65536+(xs[i+1]??0)*256+(xs[i+2]??0);
    s+=abc[(n>>18)&63]+abc[(n>>12)&63]+(i+1<xs.length?abc[(n>>6)&63]:"=")+(i+2<xs.length?abc[n&63]:"=");
  }
  return s;
}

if (require.main === module) {
  const [lo,hi]=process.argv.slice(2).map(Number);
  console.log(JSON.stringify(search(lo,hi)));
}
