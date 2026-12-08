"use strict";
function sieve(B) {
  const s = new Uint8Array(B+1), out=[];
  for (let q=2;q<=B;++q) if(!s[q]) {
    out.push(q);
    if(q*q<=B) for(let t=q*q;t<=B;t+=q)s[t]=1;
  }
  return out;
}
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n?-a:a; }
function mpow(a,e,n) {
  let r=1n;
  for (;e;e>>=1n) {if(e&1n)r=r*a%n; a=a*a%n;}
  return r;
}
function splitSmooth(n, order, B1, B2, base=2) {
  const primes=sieve(B2), factors=[n], splits=[];
  function ingest(value,stage,from,to) {
    const d=gcd(n,value);
    if(d===1n||d===n)return;
    for(let i=factors.length-1;i>=0;i--){
      const a=factors[i], b=gcd(a,d);
      if(b>1n&&b<a){factors.splice(i,1,b,a/b);splits.push({stage,from,to,component:String(a),factor:String(b)});}
    }
  }
  let y=mpow(BigInt(base),BigInt(2*order),n), cnt=0, last=2;
  for(const p of primes){
    if(p>B1)break;
    let e=p;while(e*p<=B1)e*=p;
    y=mpow(y,BigInt(e),n);last=p;
    if(++cnt%256===0)ingest(y-1n,1,2,p);
  }
  ingest(y-1n,1,2,last);
  const gaps=new Map(),blocks=[];
  let prev=0,z=1n,prod=1n,first=0;
  function flush(){
    if(!blocks.length)return;
    const d=gcd(prod,n);
    if(d!==1n){
      if(d!==n)ingest(prod,2,first,prev);
      for(const [p,v] of blocks)ingest(v,2,p,p);
    }
    blocks.length=0;prod=1n;
  }
  for(const p of primes){
    if(p<=B1)continue;
    const delta=p-prev;
    if(!gaps.has(delta))gaps.set(delta,mpow(y,BigInt(delta),n));
    z=z*gaps.get(delta)%n;prev=p;
    if(!blocks.length)first=p;
    blocks.push([p,z-1n]);prod=prod*(z-1n)%n;
    if(blocks.length===512)flush();
  }
  flush();factors.sort((a,b)=>a<b?-1:a>b?1:0);
  if(factors.reduce((a,b)=>a*b,1n)!==n)throw Error("factor product");
  return {order,B1,B2,base,stage1_residue:String(y),splits,factors:factors.map(String)};
}
if(typeof module!=="undefined" && require.main===module) {
  const fs=require("node:fs"),path=require("node:path");
  const [filename,mode,B1,B2]=process.argv.slice(2);
  const q=JSON.parse(fs.readFileSync(path.resolve(filename),"utf8")).find(x=>x.mode===Number(mode));
  console.log(JSON.stringify(splitSmooth(BigInt(q.residual),q.order,Number(B1),Number(B2))));
}
