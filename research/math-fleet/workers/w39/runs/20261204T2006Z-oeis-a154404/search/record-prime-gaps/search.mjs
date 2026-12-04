function gapExperiment(records,clamp=40){
 const bases=[2n,325n,9375n,28178n,450775n,9780504n,1795265022n];
 function prime(n){if(n<3n||n%2n===0n)return n===2n;if(n>=2n**64n)throw Error("outside deterministic primality range");
  let e=n-1n,k=0;while(e%2n===0n){e>>=1n;k++;}for(const base of bases){let a=base%n;if(a===0n)continue;let x=1n,d=e;while(d){if(d&1n)x=x*a%n;d>>=1n;if(d)a=a*a%n;}
    if(x===1n||x===n-1n)continue;let ok=false;for(let i=1;i<k;i++){x=x*x%n;if(x===n-1n){ok=true;break;}}if(!ok)return false;}return true;
 }
 function offsets(max){const F=[1n,2n],C=[1n];while(F.at(-1)+F.at(-2)<=max)F.push(F.at(-1)+F.at(-2));for(let t=1,x=1n;;t++){x=x*BigInt(4*t+2)/BigInt(t+2);if(x>max)break;C.push(x);}
  const mp=new Map();for(let i=0;i<F.length;i++)for(let j=0;j<C.length;j++){const x=F[i]+C[j];if(x>max)continue;const old=mp.get(x);if(old)old.push([i+2,j+1]);else mp.set(x,[[i+2,j+1]]);}return [...mp].sort((a,b)=>a[0]<b[0]?-1:1);
 }
 const small=[];for(let p=2;p<1500;p++)if(small.every(q=>p%q!==0))small.push(p);
 const reports=[];
 for(const [pText,g] of records){const p0=BigInt(pText),p1=p0+BigInt(g);if(!prime(p0)||!prime(p1))throw Error("nonprime boundary");
  for(let j=1;j<g;j++)if(prime(p0+BigInt(j)))throw Error("record contains a prime");
  const shifts=offsets(p1-4n),c=new Uint16Array(g),t=new Uint16Array(g),picks=Array.from({length:g},()=>[]),screen=new Uint8Array(g);
  let mrCalls=0,killedTotal=0,killedOdd=0,peak=0,peakOdd=0,totalOddElig=0;
  const xSmall=shifts.filter(([x])=>x<BigInt(g));const gapHistogram={};
  for(let j=1;j<g;j++){const n=p0+BigInt(j),kills=xSmall.filter(([x])=>x<BigInt(j)),odd=kills.filter(([x])=>(n-x)%2n===1n).length;
   killedTotal+=kills.length;killedOdd+=odd;peak=Math.max(peak,kills.length);peakOdd=Math.max(peakOdd,odd);totalOddElig+=shifts.filter(([x])=>n-x>=3n&&(n-x)%2n===1n).length;
   gapHistogram[odd]=(gapHistogram[odd]||0)+1;}
  const stats={};let remaining=g-1;
  for(let i=0;i<shifts.length&&remaining;i++){const [x,ij]=shifts[i],left=p0-x;screen.fill(0);
   for(const q of small){const Q=BigInt(q),r=Number((Q-(left%Q)+Q)%Q);for(let j=r;j<g;j+=q){if(left+BigInt(j)!==Q)screen[j]=1;}}
   for(let j=1;j<g;j++){if(c[j]>=clamp||screen[j])continue;const resid=left+BigInt(j);if(resid<=2n||resid>p0&&resid<p1)continue;mrCalls++;if(!prime(resid))continue;
    c[j]++;t[j]+=ij.length;picks[j].push(i);if(c[j]===clamp)remaining--;
   }
  }
  const minDistinct=Math.min(...c.slice(1)),minTriples=Math.min(...t.slice(1));
  if(minDistinct>=clamp||minTriples>=clamp)throw Error("raise clamp to certify independent minima");
  const minimizers=[];for(let j=1;j<g;j++){stats[c[j]]=(stats[c[j]]||0)+1;if(c[j]!==minDistinct&&t[j]!==minTriples)continue;const n=p0+BigInt(j);minimizers.push({n:String(n),delta:j,distinct:c[j],registered:t[j],primeWitnesses:picks[j].map(i=>{const [x,pair]=shifts[i];return {shift:String(x),p:String(n-x),pairs:pair};})});}
  reports.push({p0:pText,p1:String(p1),width:g,interiorCount:g-1,maxShiftCount:shifts.length,eligibleParityCorrectShiftOccurrences:totalOddElig,allShiftOccurrencesInGap:killedTotal,parityCorrectShiftOccurrencesInGap:killedOdd,maximumDistinctEliminated:peak,maximumParityCorrectEliminated:peakOdd,meanParityCorrectEliminated:killedOdd/(g-1),parityCorrectGapShare:killedOdd/totalOddElig,oddGapKillHistogram:gapHistogram,clamp,millerRabinCallsAfterPreSieve:mrCalls,minDistinct,minTriples,clippedHistogram:stats,minimizers});
 }
 return reports;
}

function testMITM(n,config){
 if(n<config.lower||n>config.upper||n%config.base!==config.residue)return {included:false,reason:"range or base"};
 const fs=[1,2],cs=[1];while(fs.at(-1)+fs.at(-2)<=config.upper)fs.push(fs.at(-1)+fs.at(-2));
 for(let i=1,x=1n;;i++){x=x*BigInt(4*i+2)/BigInt(i+2);if(x>BigInt(config.upper))break;cs.push(Number(x));}
 const shifts=[...new Set(fs.flatMap(f=>cs.map(c=>f+c)).filter(x=>x+3<=config.upper))].filter(s=>[2,3,17,19].every(p=>(config.residue-s)%p!==0||s+p>=config.lower));
 for(const half of [config.leftPrimes,config.rightPrimes]){let rows=shifts;for(const p of half){const scores=Array.from({length:p},(_,r)=>[rows.filter(s=>s%p!==r||s+p>=config.lower).length,r]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const rank=scores.findIndex(x=>x[1]===n%p)+1;if(rank>config.branching)return {included:false,p,residue:n%p,rank,threshold:config.branching};rows=rows.filter(s=>s%p!==n%p||s+p>=config.lower);}}
 return {included:true};
}

function factorTools(){
const gcd=(u,v)=>{while(v)[u,v]=[v,u%v];return u<0n?-u:u;};
const pow=(a,b,m)=>{let v=1n;for(;b;b>>=1n,a=a*a%m)if(b&1n)v=v*a%m;return v;};
function probable(n){if(n<2n)return false;for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n]){if(n%p===0n)return n===p;}
let e=n-1n,s=0;while(e%2n===0n){s++;e/=2n;}for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n,3n,5n,7n,11n,13n,17n,19n]){if(a%n===0n)continue;let x=pow(a,e,n);if(x===1n||x===n-1n)continue;let ok=false;for(let j=1;j<s;j++){x=x*x%n;if(x===n-1n){ok=true;break;}}if(!ok)return false;}return true;}
function split(n){if(n%2n===0n)return 2n;if(n%3n===0n)return 3n;for(let cc=1n;;cc++){let y=2n,r=1n,d=1n,x,ys;const f=z=>(z*z+cc)%n;
while(d===1n&&r<10000000n){x=y;for(let j=0n;j<r;j++)y=f(y);for(let k=0n;k<r&&d===1n;k+=96n){ys=y;let q=1n,chunk=r-k<96n?r-k:96n;for(let i=0n;i<chunk;i++){y=f(y);q=q*(x-y)%n;}d=gcd(q,n);}r*=2n;}
if(d===n){do{ys=f(ys);d=gcd(x-ys,n);}while(d===1n);}if(d>1n&&d<n)return d;}}
function factors(n){if(n===1n)return [];if(probable(n))return [n];let q=split(n);return [...factors(q),...factors(n/q)].sort((a,b)=>a<b?-1:1);}
return {gcd,pow,probable,split,factors};
}

function auditGapMinima(vals,factorKit){
 const {factors,pow,gcd}=factorKit,tree={},modProofKeys=new Map();
 function lucas(p){if(p===2n||tree[p])return;const fac=factors(p-1n);const f={};for(const q of fac){lucas(q);f[q]=(f[q]||0)+1;}if(fac.reduce((a,b)=>a*b,1n)!==p-1n)throw Error("p-1 decomposition");for(let g=2n;g<p;g++){if(pow(g,p-1n,p)===1n&&Object.keys(f).every(q=>gcd(pow(g,(p-1n)/BigInt(q),p)-1n,p)===1n)){tree[p]={generator:String(g),factors:f};return;}}throw Error("unchecked prime");}
 const primes=[];for(let p=2;p<=1000;p++)if(primes.every(q=>p%q!==0))primes.push(p);
 function strongComposite(n,a){const b=BigInt(a)%n;if(!b)return false;let s=0,d=n-1n;while(d%2n===0n){d/=2n;s++;}let x=pow(b,d,n);if(x===1n||x===n-1n)return false;for(let j=1;j<s;j++){x=x*x%n;if(x===n-1n)return false;}return true;}
 function classify(r){for(const p of primes){const q=BigInt(p);if(r%q===0n&&r>q)return ["factor",p];}
  if(r%2n===0n)throw Error("unexpected even");
  for(const a of [2,3,5,7,11,13,17,19,325,9375,28178,450775,9780504,1795265022])if(strongComposite(r,a))return ["strongComposite",a];
  lucas(r);return ["Lucas"];
 }
 const ids=[];
 function fib(s){if(s===0)return [0n,1n];const [a,b]=fib(s>>1),c=a*(2n*b-a),d=a*a+b*b;return s%2?[d,c+d]:[c,d];}
 function cat(t){let v=1n;for(let j=1;j<=t;j++)v=v*BigInt(t+j)/BigInt(j);return v/BigInt(t+1);}
 for(const v of vals){for(const w of v.minimizers){const n=BigInt(w.n),refs=new Map();
   for(let s=2;;s++){const f=fib(s)[0];if(f+1n>n-3n)break;for(let t=1;;t++){const x=f+cat(t);if(x>n-3n)break;if(!refs.has(x))refs.set(x,[]);refs.get(x).push([s,t]);}}
   const all=[],ps=[];let count=0;
   for(const [x,pair] of [...refs].sort((a,b)=>a[0]<b[0]?-1:1)){const r=n-x,proof=classify(r);all.push([String(x),...proof]);if(proof[0]!=="Lucas")continue;ps.push({shift:String(x),p:String(r),pairs:pair});count+=pair.length;}
   if(JSON.stringify(ps)!==JSON.stringify(w.primeWitnesses)||count!==w.registered||ps.length!==w.distinct)throw Error("independent classification mismatch");
   ids.push({n:w.n,eligibleDistinct:refs.size,primeCount:ps.length,registered:count,rows:all});
  }}
 const endpoints=[];for(const v of vals){for(const p of [BigInt(v.p0),BigInt(v.p1)]){lucas(p);endpoints.push(String(p));}}
 return {method:"Independent fast-doubling Fibonacci and factorial-ratio binomial Catalan enumeration. Each composite residual supplies a proper factor or a strong compositeness witness. Every surviving prime and all eight gap endpoints have a recursive Lucas certificate.",endpoints,lucasNodes:tree,minimizers:ids};
}

function validateNodeTree(nodes){
 function expo(a,e,m){let acc=1n;for(const bit of e.toString(2)){acc=acc*acc%m;if(bit==='1')acc=acc*a%m;}return acc;}
 function gcd(x,y){return y?gcd(y,x%y):x<0n?-x:x;}
 const trusted=new Set(["2"]);for(const p of Object.keys(nodes).sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)){
  const q=BigInt(p),{generator,factors}=nodes[p],g=BigInt(generator);let product=1n;
  if(g<=1n||g>=q||expo(g,q-1n,q)!==1n)throw Error("Lucas power");for(const [r,e] of Object.entries(factors)){
   if(!trusted.has(r)||!Number.isSafeInteger(e)||e<=0)throw Error("bad factor");product*=BigInt(r)**BigInt(e);
   if(gcd(expo(g,(q-1n)/BigInt(r),q)-1n,q)!==1n)throw Error("Lucas order");}
  if(product!==q-1n)throw Error("incomplete factorization");
  trusted.add(p);}
 return trusted;
}

// Run with Node.js. With --certificates, print the complete four-minimizer
// compositeness and Lucas proof bundle. The default prints the finite search.
// Data: B. Nyman and T. R. Nicely, J. Integer Sequences 6 (2003), Article
// 03.3.1, Table 1, the four dagger-marked maximal prime gaps.
// https://cs.uwaterloo.ca/journals/JIS/VOL6/Nicely/nicely2.pdf
const records=[["1189459969825483",916],["1686994940955803",924],["1693182318746371",1132],["43841547845541059",1184]];
const reports=gapExperiment(records,40);
// Only two integers in the 1.2-to-1.8-quadrillion MITM interval have its
// base residue 1921 modulo 1938. Check the original half-ranking at each.
const cfg={"lower":1200000000000001,"upper":1800000000000000,"base":1938,"residue":1921,"leftPrimes":[29,37,43,53],"rightPrimes":[31,23,41,47],"branching":7,"keep":4096,"extraPrimes":[5,7,11,13,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199]};
const overlap=[];
for(const [origin,gap] of records)for(let j=1;j<gap;j++){
 const n=BigInt(origin)+BigInt(j);
 if(n%1938n!==1921n)continue;
 if(n>=50000000000001n&&n<=1200000000000000n)throw Error("91-progression deconfliction needs exact lookup");
 if(n>=BigInt(cfg.lower)&&n<=BigInt(cfg.upper)){
  const z=testMITM(Number(n),cfg);if(z.included)throw Error("old MITM member");
  // The fused normalized search through 2 quadrillion used this stricter base.
  if(n%1742262n===577507n)throw Error("old fused progression overlap");overlap.push([String(n),z]);
 }
}
const certificates=auditGapMinima(reports,factorTools());
const proved=validateNodeTree(certificates.lucasNodes);
for(const p of certificates.endpoints)if(!proved.has(p))throw Error("missing endpoint certificate");
for(const g of reports)for(const m of g.minimizers)for(const w of m.primeWitnesses)if(!proved.has(w.p))throw Error("missing witness certificate");
console.log(JSON.stringify(process.argv.includes("--certificates")?certificates:{reports,overlap},null,2));
