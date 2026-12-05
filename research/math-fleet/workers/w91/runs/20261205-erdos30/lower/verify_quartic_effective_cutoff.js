"use strict";
// Enumerate all prime powers below the effective uniform cutoff. Residuals
// require a separate explicit witness. Every acceptance uses integer arithmetic.
const zlib = require("node:zlib");
const args = process.argv.slice(2).filter(arg => arg !== '--sharp-boundary');
const sharpBoundary = process.argv.includes('--sharp-boundary');
const cutoff = sharpBoundary ? 35940025 : 53699584;
const spf = new Uint16Array((cutoff >> 1)+2);
for (let i=3;i*i<=cutoff+1;i+=2) {
  if (spf[i>>1]) continue;
  for(let m=i*i;m<=cutoff+1;m+=2*i) if(!spf[m>>1]) spf[m>>1]=i;
}
function factors(n) {
  const out=[];
  if(n%2===0){out.push(2);while(n%2===0)n/=2;}
  while(n>1){const p=spf[n>>1]||n;out.push(p);do{n/=p;}while(n%p===0);}
  return out;
}
function settles(q,ps) {
  const r=Math.ceil(Math.sqrt(q));
  if ((r-1)*(r-1)>=q || r*r<q) throw Error("bad square root");
  const error = sharpBoundary ? 9*r : 11*r+6;
  const rad=ps.reduce((a,b)=>a*BigInt(b),1n);
  let sum=ps.reduce((a,b)=>a+rad/BigInt(b),0n), den=1n, num=1n;
  for(let k=0;;k++){
    const K=(ps.length-k+1)*2**k;
    if(sum<rad && BigInt(q)*num*(rad-sum) >
          BigInt(K*error+16)*den*rad) return true;
    if(k===ps.length) return false;
    const p=BigInt(ps[k]);sum-=rad/p;num*=p-1n;den*=p;
  }
}
const residualPrimes=[], residualExtensions=[];
let tested=0, testedRoots=0;
function check(q,p,k) {
  tested++;if(k===1)testedRoots++;
  const ps=[...new Set([...factors(q-1),...factors(q+1)])].sort((a,b)=>a-b);
  if(!settles(q,ps)) {
    if(k===1) residualPrimes.push(q);
    else residualExtensions.push([q,p,k]);
  }
}
for(let p=2;p<cutoff;p+=(p===2?1:2)){
  if(p!==2&&spf[p>>1])continue;
  if(p>=5)check(p,p,1);
  for(let q=p*p,k=2;q<cutoff;q*=p,k++) if(q>=5)check(q,p,k);
}
residualExtensions.sort((a,b)=>a[0]-b[0]);
function fmtResidualPrimes() {return residualPrimes.join("\n")+"\n";}
const digest = s=>require("node:crypto").createHash("sha256").update(s).digest("hex");
const summary={cutoff,checked_prime_powers:tested,checked_primes:testedRoots,
  unresolved_primes:residualPrimes.length,
  largest_unresolved_prime:residualPrimes.at(-1),
  unresolved_nonprime_powers:residualExtensions.length,
  largest_unresolved_nonprime_power:residualExtensions.at(-1),
  newline_separated_prime_sha256:digest(fmtResidualPrimes()),
  extensions_sha256:digest(JSON.stringify(residualExtensions))};
const mode=args[0]||"summary";
if(mode==="summary") console.log(JSON.stringify(summary));
else if(mode==="prime-list") process.stdout.write(fmtResidualPrimes());
else if(mode==="extensions") console.log(JSON.stringify(residualExtensions));
else if(mode==="packed"){
  const chunk=Number(args[1]||0);
  const size=12000;
  const raw=Buffer.from(fmtResidualPrimes());
  const data=zlib.gzipSync(raw,{level:9});
  const start=chunk*size;
  if(start>=data.length) throw Error("chunk outside archive");
  console.log(JSON.stringify({summary,bytes:data.length,sha256:digest(data),
    chunk,chunks:Math.ceil(data.length/size),b64:data.subarray(start,start+size).toString("base64")}));
}else throw Error("unknown mode");
