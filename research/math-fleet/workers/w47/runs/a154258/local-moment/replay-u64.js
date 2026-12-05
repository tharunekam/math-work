"use strict";
function decode64(s) {
  const a="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const out=[];
  for(let i=0;i<s.length;i+=4) {
    const j1=a.indexOf(s[i]),j2=a.indexOf(s[i+1]);
    const j3=a.indexOf(s[i+2]),j4=a.indexOf(s[i+3]);
    if(j1<0||j2<0)throw Error("invalid base64");
    out.push((j1<<2)|(j2>>4));
    if(j3>=0)out.push(((j2&15)<<4)|(j3>>2));
    if(j4>=0)out.push(((j3&3)<<6)|j4);
  }
  return Uint8Array.from(out);
}
function primeByBases(n) {
  const b=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n];
  if(n<2n || n>=318665857834031151167461n)return false;
  if(b.includes(n))return true;
  if(n%2n===0n)return false;
  const e=(n-1n).toString(2),odd=e.replace(/0+$/,""),v=e.length-odd.length;
  for(const a of b) {
    let r=1n;
    for(const bit of odd) {
      r=(r*r)%n;
      if(bit==="1")r=(r*a)%n;
    }
    if(r===1n || r===n-1n)continue;
    let ok=false;
    for(let j=1;j<v;j++) {
      r=(r*r)%n;
      if(r===n-1n){ok=true;break;}
      if(r===1n)break;
    }
    if(!ok)return false;
  }
  return true;
}
function replay(lo,hi,data) {
  const f=[0n,1n],M=142364432578830n,r=7911893604056n,N=(1n<<64n)-1n;
  while(f[f.length-1]<=N)f.push(f[f.length-1]+f[f.length-2]);
  if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<0||hi<lo||data.length!==8*(hi-lo+1))throw Error("range/length");
  let count=0;
  for(let k=lo;k<=hi;k++) {
    const n=r+BigInt(k)*M;
    if(n>N || n%2n!==0n)throw Error("domain");
    const ps=new Set(),ss=new Set(),ts=new Set();
    for(let j=0;j<4;j++) {
      const offset=8*(k-lo)+2*j,s=data[offset],t=data[offset+1];
      if(s<2||t<2||s>=f.length||t>=f.length||!(f[s]%2n||f[t]%2n)) throw Error("indices");
      const p=n-f[s]-f[t]**2n;
      if(p<3n||p%2n===0n||!primeByBases(p))throw Error("primality at "+k);
      ps.add(p);ss.add(s);ts.add(t);count++;
    }
    if(ps.size!==4||ss.size!==4||ts.size!==4)throw Error("coordinate duplication");
  }
  return {lo,hi,verifiedInputs:hi-lo+1,verifiedTriples:count};
}

if (require.main===module) {
  const fs=require("node:fs"),path=require("node:path");
  const dir=process.argv[2];
  const manifest=JSON.parse(fs.readFileSync(path.join(dir,"manifest.json"),"utf8"));
  let next=0,triples=0;
  for(const s of manifest.shards) {
    if(s.lo!==next)throw Error("noncontiguous shards");
    const result=replay(s.lo,s.hi,fs.readFileSync(path.join(dir,s.path)));
    next=result.hi+1;triples+=result.verifiedTriples;
  }
  if(!manifest.complete || next!==129575 || triples!==518300)throw Error("incomplete domain");
  console.log(JSON.stringify({inputs:next,distinctWitnesses:triples}));
}
