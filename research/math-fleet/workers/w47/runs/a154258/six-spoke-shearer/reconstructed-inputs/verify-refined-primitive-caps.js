"use strict";
const precision = 192n, scale = 1n << precision, logBits = 72n, unit = 1n << logBits;
function integerSqrt(n) {
  if (n < 2n) return n;
  let a=1n << BigInt(Math.ceil(n.toString(2).length/2));
  for (;;) { const b=(a+n/a)/2n; if(b>=a)return a; a=b; }
}
function logNormalized(lo,hi) {
  if(lo<scale || hi>=2n*scale || hi<lo) throw Error("unnormalized interval");
  let prefix=0n;
  for(let i=0n;i<logBits;i++) {
    lo=lo*lo/scale; hi=(hi*hi+scale-1n)/scale;
    if(lo>=2n*scale){lo/=2n;hi=(hi+1n)/2n;prefix=prefix*2n+1n;}
    else if(hi<2n*scale)prefix*=2n;
    else throw Error("log interval crossed a binary digit");
  }
  return [prefix,prefix+1n];
}
function logInteger(n) {
  if(n<1n)throw Error("positive logarithm required");
  const e=BigInt(n.toString(2).length-1),d=1n<<e,lo=n*scale/d,hi=(n*scale+d-1n)/d;
  const z=logNormalized(lo,hi);return z.map(t=>t+e*unit);
}
const root=integerSqrt(5n*scale*scale);
if(root*root>5n*scale*scale || (root+1n)**2n<=5n*scale*scale)throw Error("square root enclosure");
const alpha=logNormalized((scale+root)/2n,(scale+root+2n)/2n);
function powMod(a,n,p){let r=1n;while(n){if(n&1n)r=r*a%p;a=a*a%p;n>>=1n;}return r;}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function factorSmall(n) {
  if(!Number.isSafeInteger(n)||n<1||n>1000000000)throw Error("trial factorization range");
  const out=[];for(let d=2;d*d<=n;d+=d===2?1:2){if(n%d===0){out.push(d);while(n%d===0)n/=d;}}
  if(n>1)out.push(n);return out;
}
function lucasMod(d,p) {
  let a=2n,b=1n,s=1n;
  for(const t of d.toString(2)){
    const ab=(a*b-s)%p;
    if(t==="0"){a=(a*a-2n*s)%p;b=ab;s=1n;} else {a=ab;b=(b*b+2n*s)%p;s=-1n;}
  }
  return (a+p)%p;
}
function lucasSmall(n){let a=2n,b=1n;for(let i=0;i<n;i++)[a,b]=[b,a+b];return a;}
function classifyHit(primes,N,val) {
  const p=BigInt(val), k=(p-1n)/BigInt(2*N);
  if((p-1n)!==k*BigInt(2*N))throw Error("outside rank progression");
  for(let a=2n;a<24n;a++){
    const g=gcd(a,p);
    if(g>1n && g<p)return {p:val,status:"composite-divisor",factor:String(g)};
    if(powMod(a,p-1n,p)!==1n)return {p:val,status:"composite-Fermat",witness:Number(a)};
  }
  const qs=[...new Set([2,...primes,...factorSmall(Number(k))])].sort((a,b)=>a-b);
  let rest=p-1n;for(const q of qs){const t=BigInt(q);while(rest%t===0n)rest/=t;}
  if(rest!==1n)throw Error("incomplete p-1 factorization");
  const witnesses=[];
  for(const q of qs){
    let ok=false;
    for(let a=2n;a<=256n;a++){
      const v=powMod(a,(p-1n)/BigInt(q),p);
      if(v!==1n && gcd(v-1n,p)===1n && powMod(v,BigInt(q),p)===1n){witnesses.push([q,Number(a)]);ok=true;break;}
    }
    if(!ok)return {p:val,status:"unclassified"};
  }
  let valuation=0;
  for(let m=0;m<2**primes.length;m++){
    let d=1,odd=primes.length%2;
    for(let i=0;i<primes.length;i++)if(m&(1<<i)){d*=primes[i];odd=1-odd;}
    let power=p, v=0;
    while(lucasMod(d,power)===0n){power*=p;v++;}
    valuation+=odd?-v:v;
  }
  if(valuation<0)throw Error("negative valuation");
  return {p:val,status:"prime",witnesses,valuation};
}
function refinedCap(base){
 const S=base.S, mode=base.mode, primes=mode===3?[3,...S]:S.slice(), N=primes.reduce((v,p)=>v*p,1), phi=primes.reduce((v,p)=>v*(p-1),1);
 const end=base.end, T=2n*BigInt(N)*(BigInt(end)+1n)+1n;
 let upper=BigInt(phi)*alpha[1];
 for(let m=0;m<2**primes.length;m++){
   let d=1,odd=primes.length%2;
   for(let i=0;i<primes.length;i++)if(m&(1<<i)){d*=primes[i];odd=1-odd;}
   if(d>128){if(odd) upper++; continue;}
   const logL=logInteger(lucasSmall(d));
   if(odd)upper+=BigInt(d)*alpha[1]-logL[0];else upper+=logL[1]-BigInt(d)*alpha[0];
 }
 const classified=base.lucas_hits.map(v=>classifyHit(primes,N,v));
 let smallCount=0;
 for(const row of classified){
   if(row.status==="unclassified")smallCount++;
   if(row.status==="prime"&&row.valuation>0){smallCount++;upper-=BigInt(row.valuation)*logInteger(BigInt(row.p))[0];}
 }
 const lower=logInteger(T)[0], count=Number(upper/lower)+smallCount;
 if(count>base.cap)throw Error("refined cap increased");
 return {S,mode,end,previous:base.cap,classified_hits:classified,log_precision:Number(logBits),residual_log_upper:String(upper),threshold_log_lower:String(lower),cap:count};
}
function auditRefinement(base,row) {
  const primes=base.mode===3?[3,...base.S]:base.S.slice();
  function fib(n,m){
    if(!n)return [0n,1n];const [a,b]=fib(Math.floor(n/2),m);
    const c=a*(2n*b-a)%m, d=(a*a+b*b)%m;
    return n%2?[d,(c+d)%m]:[c,d];
  }
  function lucas(n,m){const [a,b]=fib(n,m);return ((2n*b-a)%m+m)%m;}
  if(row.classified_hits.length!==base.lucas_hits.length)throw Error("classification count");
  for(const [i,hit] of row.classified_hits.entries()) {
    if(hit.p!==base.lucas_hits[i])throw Error("hit mismatch");
    const p=BigInt(hit.p);
    if(hit.status==="composite-Fermat"){if(powMod(BigInt(hit.witness),p-1n,p)===1n)throw Error("false Fermat witness");continue;}
    if(hit.status==="composite-divisor"){const f=BigInt(hit.factor);if(f<=1n||f>=p||p%f)throw Error("false divisor");continue;}
    if(hit.status==="unclassified")continue;
    if(hit.status!=="prime")throw Error("unrecognized classification");
    let residual=p-1n;
    for(const [q,base] of hit.witnesses){
      const l=BigInt(q),a=BigInt(base);
      if(factorSmall(q).join()!==String(q)||residual%l)throw Error("Lucas factor");
      if(powMod(a,p-1n,p)!==1n || gcd(powMod(a,(p-1n)/l,p)-1n,p)!==1n)throw Error("Lucas witness");
      while(residual%l===0n)residual/=l;
    }
    if(residual!==1n)throw Error("incomplete factorization");
    function sum(d,ix,sign){if(ix<primes.length)return sum(d,ix+1,-sign)+sum(d*primes[ix],ix+1,sign);
      let m=p,k=0;while(lucas(d,m)===0n){m*=p;k++;}return sign*k;
    }
    if(sum(1,0,1)!==hit.valuation)throw Error("independent primitive valuation");
  }
  if(JSON.stringify(row)!==JSON.stringify(refinedCap(base)))throw Error("refinement replay");
}
module.exports={refinedCap,auditRefinement};
if(require.main===module){
 const fs=require("node:fs"),path=require("node:path");
 const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
 const files=read("high-support-complete-308.json").files,base=files.flatMap(read),manifest=read("refined-primitive-caps.json"),rows=manifest.files.flatMap(read);
 if(rows.length!==308||rows.length!==base.length)throw Error("total");
 for(let i=0;i<rows.length;i++)auditRefinement(base[i],rows[i]);
 console.log(rows.length, rows.reduce((n,z)=>n+z.previous-z.cap,0));
}
