"use strict";
function enumerateSmallPrimes(bound){
 const sieve=new Uint8Array(bound+1),result=[];for(let p=2;p<=bound;p++)if(!sieve[p]){result.push(p);if(p*p<=bound)for(let j=p*p;j<=bound;j+=p)sieve[j]=1}return result;
}
function certifyAll(request){
 const trial=enumerateSmallPrimes(Math.ceil(Math.sqrt(Math.max(...request.slice(-3))))+1);
 function factor(n){let f=[];for(const p of trial){if(p*p>n)break;if(n%p)continue;let e=0;do{n/=p;e++}while(n%p===0);f.push([p,e])}if(n>1)f.push([n,1]);return f}
 function pow(a,e,n){let v=1n;while(e){if(e&1n)v=v*a%n;a=a*a%n;e>>=1n}return v}
 function gcd(a,b){while(b){let r=a%b;a=b;b=r}return a<0n?-a:a}
 const table=new Map();function build(p){if(table.has(p)||p===2)return;let n=BigInt(p),e=n-1n,f=factor(p-1);for(const [q] of f)build(q);
  let gen=2n;while(gen<n){if(pow(gen,e,n)===1n&&f.every(([q])=>gcd(pow(gen,e/BigInt(q),n)-1n,n)===1n))break;gen++}if(gen===n)throw Error("Lucas failed "+p);
  table.set(p,[p,Number(gen),f]);}for(const p of request)build(p);return [...table.values()].sort((a,b)=>a[0]-b[0]);
}
function replayAll(rows,wanted){
 function modularPower(a,e,n){let acc=1n;for(const bit of e.toString(2)){acc=acc*acc%n;if(bit==="1")acc=acc*a%n}return acc}
 function gg(a,b){return b===0n?(a<0n?-a:a):gg(b,a%b)}
 let proven=new Set([2]),edges=0,exponents=0;for(const [p,g,fs] of rows){
  if(!Number.isSafeInteger(p)||!Number.isSafeInteger(g)||proven.has(p)||p<=2||g<2||g>=p)throw Error("domain");
  const N=BigInt(p),a=BigInt(g),h=N-1n;let factorization=1n,prev=0;
  for(const [q,k] of fs){if(!proven.has(q)||q<=prev||!Number.isInteger(k)||k<1)throw Error("factor DAG");prev=q;factorization*=BigInt(q)**BigInt(k);edges++;exponents+=k;
   if(gg(N,modularPower(a,h/BigInt(q),N)-1n)!==1n)throw Error("Lucas gcd")}
  if(factorization!==h||modularPower(a,h,N)!==1n)throw Error("Lucas equality");proven.add(p);}
 for(const p of wanted)if(!proven.has(p))throw Error("missing target");return {verified: wanted.length,nodes:proven.size,edges,factors_with_multiplicity:exponents};
}
function fromPacket(m,hex){
 const f=[0,1];while(f.at(-1)<=m*m+2*m)f.push(f.at(-1)+f.at(-2));
 const original=new Map();
 for(let j=2;f[j]**2<2*m;j++)for(let i=2;f[i]+f[j]**2<=2*m;i++){if(f[i]%2===0&&f[j]%2===0)continue;
    const u=f[i]+f[j]**2;if(!original.has(u))original.set(u,new Set());original.get(u).add(i);original.get(u).add(j);}
 const offsets=[...original.keys()].sort((a,b)=>a-b);if(hex.length!==16*offsets.length)throw Error("packet length");
 const primes=new Set(),widths=[],tuples=[];let maxOffset=0;
 for(let id=0;id<offsets.length;id++){const u=offsets[id],n=m*m+u,digits=hex.slice(16*id,16*(id+1));
   const coords=Array.from({length:8},(_,j)=>parseInt(digits.slice(2*j,2*j+2),16));
   if(new Set(coords).size!==8||coords.some(k=>!Number.isInteger(k)||k<2||k>=f.length||original.get(u).has(k)))throw Error("index exclusion");
   const values=[];for(let j=0;j<8;j+=2){const s=coords[j],t=coords[j+1],v=f[s]+f[t]**2,q=n-v;
     if(q<=2||q%2===0||q===m*m||v+q!==n||f[s]%2===0&&f[t]%2===0||!Number.isSafeInteger(q))throw Error("row");
     values.push(q);primes.add(q);maxOffset=Math.max(maxOffset,v)}
   if(new Set(values).size!==4)throw Error("duplicate prime");tuples.push([u,coords,values]);
 }
 return {offsets:offsets.length,primes:[...primes],maxOffset,tuples};
}

const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const dir=__dirname,outer=path.dirname(dir),tableFiles=fs.readdirSync(dir).filter(x=>/^nodes-\d+\.json$/.test(x)).sort();
const tab=[], trial=enumerateSmallPrimes(2101002);function factor(n){let out=[];for(let q of trial){if(q*q>n)break;let k=0;while(n%q===0){n/=q;k++}if(k)out.push([q,k])}if(n>1)out.push([n,1]);return out}
for(const name of tableFiles){for(const {count,first,last,data} of JSON.parse(fs.readFileSync(path.join(dir,name),"utf8"))){
  const bytes=Buffer.from(data,"base64");let at=0,p=0;
  function leb(){let a=0,k=1;for(;;){if(at>=bytes.length)throw Error("premature EOF");let b=bytes[at++];a+=(b%128)*k;if(!Number.isSafeInteger(a))throw Error("oversize integer");if(b<128)return a;k*=128}}
  for(let i=0;i<count;i++){p+=leb();const g=leb();if((i===0&&p!==first)||(i===count-1&&p!==last))throw Error("chunk range");tab.push([p,g,factor(p-1)]);}
  if(at!==bytes.length)throw Error("extra bytes");}}
const wanted=new Set(),roots=[],targets=new Set(),labels=fs.readdirSync(outer).filter(x=>/^witness-labels-from-.*\.json$/.test(x));let offsetCount=0;
for(const name of labels){const pack=JSON.parse(fs.readFileSync(path.join(outer,name),"utf8"));for(const [mk,packet] of Object.entries(pack.per_root_witnesses)){
 const m=Number(mk);if(roots.includes(m))throw Error("duplicate original root");roots.push(m);wanted.add(m);const re=fromPacket(m,packet);offsetCount+=re.offsets;for(const v of re.primes){targets.add(v);wanted.add(v)}
 }}
const original=enumerateSmallPrimes(2101000).filter(m=>m>=2100001);
if(JSON.stringify(roots.sort((a,b)=>a-b))!==JSON.stringify(original)||offsetCount!==30743||targets.size!==96663)throw Error("full domain");
const checked=replayAll(tab,[...wanted]);if(checked.nodes!==226990||checked.edges!==921626)throw Error("DAG totals");
console.log(JSON.stringify({...checked,root_count:roots.length,original_offsets:offsetCount,distinct_residual_primes:targets.size,prime_witnesses_per_original:4,independent_coordinates:8,exit:0},null,2));
