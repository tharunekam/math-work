"use strict";
// Run on a math-work checkout containing the unchanged W39 input packets:
//   node translated-certificates.cjs
//   node translated-certificates.cjs --cpp
// The second form compiles and runs the existing pinned C++ checker as a
// second implementation. Both forms leave the checkout unchanged.
// One standard Linux job with contents:read, Node, GCC and OpenSSL suffices.
const fs = require("node:fs");
const path = require("node:path");
const os = require("node:os");
const zlib = require("node:zlib");
const crypto = require("node:crypto");
const cp = require("node:child_process");
const search = "research/math-fleet/workers/w39/runs/20261204T2006Z-oeis-a154404/search";
const read = name => fs.readFileSync(path.join(search,name));
const json = name => JSON.parse(read(name));
function gitBlob(data) {
  return crypto.createHash("sha1").update("blob " + data.length + "\0").update(data).digest("hex");
}
// Captures all 91 archived finite progression receipts verbatim. In addition,
// forbid overlap with seven earlier full progressions or ranked-progression
// screens, even if only a shortlist from that screen was checked for primes.
const compressed = read("milestone-ap-union/receipts.json.gz");
if (gitBlob(compressed) !== "f46d1ad29010bb0447804dc42c3e2b9d00a40481") throw Error("prior receipt bundle");
const prior = JSON.parse(zlib.gunzipSync(compressed));
const exclusions = [];
function add(name, object) { exclusions.push({name,lo:object.lo,hi:object.hi,r:object.residue,m:object.modulus}); }
for(const [name, lines] of Object.entries(prior)) add(name,JSON.parse(lines.trim().split("\n").at(-1)));
if(exclusions.length !== 91 || exclusions.some(q=>q.m%1938!==0 || q.r%1938!==1921)) throw Error("published core");
for(const name of ["segmented-510510-high.jsonl","segmented-29x31-low.jsonl","exact-best-100t-A.jsonl","exact-best-100t-B.jsonl","exact-best-500t-C.jsonl","class24-exact.json","segmented-9699690-low.jsonl"]) {
  add(name,JSON.parse(read("milestone-progression/"+name).toString().trim().split("\n").at(-1)));
}
// Every published variable/normalized terminal falls into 1921 (mod 1938).
// Overlapping unrestricted sealed-b and sealed-c beams retained at most 203
// or 213 distinct rough shifts through prime 19. The selection requires a
// strictly larger score at that same exact endpoint. The third sealed-a beam
// is below all three seed bands.
for(const [name, ceiling] of [["sealed-b.log",203],["sealed-c.log",213]]) {
  const line=read("milestone-four/"+name).toString().split("\n").find(l=>l.startsWith("CRT 19 modulus 9699690 "));
  if(!line || Number(line.replace(/^.*\.\./,""))!==ceiling) throw Error("earlier beam ceiling");
}


function reconstructTarget(cert) {
 const n=cert.n, xs=cert.offset_certificate, F=[1,2], C=[1];
 while(F.at(-1)<2*n)F.push(F.at(-1)+F.at(-2));
 for(let t=1,x=1n;x<2n*BigInt(n);t++){x=x*BigInt(4*t+2)/BigInt(t+2);C.push(Number(x));}
 const all=[...new Set(F.flatMap(f=>C.map(c=>c+f)))].sort((a,b)=>a-b);
 const eligible=all.filter(s=>s+3<=n), next=all.find(s=>s+3>n);
 if(JSON.stringify(eligible)!==JSON.stringify(xs.map(q=>q[0])))throw Error('certificate shift mismatch');
 const counts=new Map(), witnesses=[];
 for(const [x,d] of xs){if(d==='prime'){witnesses.push(x);continue;}if(!Number.isSafeInteger(d)||d<2||n-x<=d||(n-x)%d!==0)throw Error('certificate divisor');counts.set(d,1+(counts.get(d)||0));}
 if(witnesses.length!==3)throw Error('exact-three seed expected');
 return {n,lo:eligible.at(-1)+3,hi:next+2,xs,counts:[...counts],witnesses};
}

function chooseTranslated(seed, exclude) {
  const {n,lo,hi,xs,witnesses}=seed, all=[...Array(200).keys()].filter(p=>p>=2&&[...Array(Math.floor(Math.sqrt(p))-1).keys()].every(i=>p%(2+i)!==0));
  const mandatoryPrimes=all.filter(p=>p>=3&&p<=71), fixed=[2,3,5,7,11,13,17,19], costs=new Map(seed.counts);
  const minM=4e9,maxM=25e9;
  function merge(r,m,p,a){let j=(a-r%p+p)%p,inv=1;while((m%p)*inv%p!==1)inv++;const t=(j*inv)%p;return [r+m*t,m*p];}
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
  function oldSums(N){const f=[1,2],c=[1];while(f.at(-1)+f.at(-2)<=N-3)f.push(f.at(-1)+f.at(-2));for(let t=1, v=1n;;t++){v=v*BigInt(4*t+2)/BigInt(t+2);if(v>BigInt(N-3))break;c.push(Number(v));}return [...new Set(f.flatMap(a=>c.map(x=>a+x)).filter(x=>x+3<=N))];}
  const archivedHi=n<3e14?200000000000000:n<7.5e14?750000000000000:null;
  const ceiling=n<3e14?203:213;
  const old=archivedHi?oldSums(archivedHi):[];const archivedCache=new Map();
  const ext=all.filter(p=>p>19&&costs.has(p));const seenMand=new Set();let candidates=[],bestRetained=0,iteration=0; 
  function plan(chosen){const mand=new Map();for(let j=0;j<3;j++){const p=chosen[j],a=witnesses[j]%p;if(mand.has(p)&&mand.get(p)!==a)return;mand.set(p,a);}
    const key=[...mand].sort((a,b)=>a[0]-b[0]).map(x=>x.join(':')).join('/');if(seenMand.has(key))return;seenMand.add(key);
    let r=0,m=1;let fixedRetained=0,assign=[];
    for(const p of fixed){const a=mand.has(p)?mand.get(p):n%p;[r,m]=merge(r,m,p,a);if(a===n%p)fixedRetained+=costs.get(p)||0;assign.push([p,a]);}
    if(r%1938===1921)return;
    let archiveScore=null;if(archivedHi){if(!archivedCache.has(r))archivedCache.set(r,old.filter(x=>fixed.every(p=>(r-x)%p!==0)).length);archiveScore=archivedCache.get(r);if(archiveScore<=ceiling)return;}
    for(const [p,a] of mand){if(p<=19)continue;if(m*p>maxM)return;[r,m]=merge(r,m,p,a);assign.push([p,a]);}
    const optional=ext.filter(p=>!mand.has(p));
    function rec(start,R,M,retained,A){if(M>=minM && retained>=bestRetained){iteration++;
      if(!exclude.some(o=>lo<=o.hi&&o.lo<=hi&&(R-o.r)%gcd(M,o.m)===0)) {
      if(retained>bestRetained){bestRetained=retained;candidates=[];}
      candidates.push({r:R,m:M,retained,assign:A,archiveScore,mandatory:[...mand]}); }
    }
    for(let j=start;j<optional.length;j++){const p=optional[j];if(M*p>maxM)break;const [R2,M2]=merge(R,M,p,n%p);rec(j+1,R2,M2,retained+costs.get(p),[...A,[p,n%p]]);}}
    rec(0,r,m,fixedRetained,assign);
  }
  for(const a of mandatoryPrimes)for(const b of mandatoryPrimes)for(const c of mandatoryPrimes)plan([a,b,c]);
  const unique=new Map();for(const v of candidates){const k=v.r+':'+v.m;if(unique.has(k))continue;const newCovered=xs.filter(([shift])=>v.assign.some(([p,r])=>(shift-r)%p===0&&lo-shift>p)).length;v.unresolved=xs.length-newCovered;v.bitCost=Math.log2(v.m);v.preservedPerBit=v.retained/v.bitCost;v.first=lo+(v.r-lo%v.m+v.m)%v.m;v.total=Math.floor((hi-v.first)/v.m)+1;unique.set(k,v);}
  const ranked=[...unique.values()].sort((a,b)=>a.unresolved-b.unresolved||b.preservedPerBit-a.preservedPerBit||a.m-b.m||a.r-b.r);
  return {seed:n,lo,hi,witnesses,oldCertRows:xs.length,forcedAssignments:seenMand.size,candidateEvaluations:iteration,searchBudget:[minM,maxM],maxRetained:bestRetained,tiedMaxRetentionFamilies:ranked.length,leader:ranked[0],runners:ranked.slice(1,3),oldSealedUpper:archivedHi,oldSealedCeiling:archivedHi?ceiling:null};
}

function clipSelected(designed,cap) {
  const {config:{upper,base,residue},shortlist}=designed;
  const F=[1,2], C=[1];
  while(F.at(-1)+F.at(-2)<=upper)F.push(F.at(-1)+F.at(-2));
  for(let t=1,x=1n;;t++){x=x*BigInt(4*t+2)/BigInt(t+2);if(x>BigInt(upper))break;C.push(Number(x));}
  const pairs=new Map();
  for(let s=0;s<F.length;s++){for(let t=0;t<C.length;t++){const shift=F[s]+C[t];if(shift+3>upper)continue;if(!pairs.has(shift))pairs.set(shift,[]);pairs.get(shift).push([s+2,t+1]);}}
  const ordered=[...pairs.keys()].sort((a,b)=>a-b);
  const small=[2];for(let i=3;i<=499;i+=2){if(small.every(p=>i%p!==0))small.push(i);}
  function pow(a,e,m){let v=1n;while(e){if(e&1n)v=v*a%m;e>>=1n;if(e)a=a*a%m;}return v;}
  function mr(p){
    for(const q of small){if(p===q)return true;if(p%q===0)return false;}
    if(p<2)return false;
    const n=BigInt(p);let e=n-1n,j=0;while(!(e&1n)){e>>=1n;j++;}
    for(const b of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
      if(b%n===0n)continue;let x=pow(b%n,e,n);if(x===1n||x===n-1n)continue;
      let good=false;for(let i=1;i<j;i++){x=x*x%n;if(x===n-1n){good=true;break;}}if(!good)return false;
    }return true;
  }
  let best=Infinity,winners=[],bins={},countsBelowOrAt12=[],seq=2166136261,firsts=[];
  for(const [rank,n] of shortlist){
    let count=0;const witnesses=[];
    for(const x of ordered){const p=n-x;if(p<3)break;if(p%2===0||!mr(p))continue;count++;witnesses.push([p,x,pairs.get(x)]);if(count>=cap)break;}
    bins[count]=(bins[count]||0)+1;seq=Math.imul((seq^count)>>>0,16777619)>>>0;
    if(count<cap)countsBelowOrAt12.push([n,count]);if(count<best){best=count;winners=[];}if(count===best&&count<cap)winners.push({n,score:rank,distinctPrimeShifts:count,representationCount:witnesses.reduce((a,r)=>a+r[2].length,0),witnesses});
    if(firsts.length<4)firsts.push([n,count]);
  }
  return {tested:shortlist.length,minDistinct:best,winners,histogramClippedOnlyForCountsAbove12:bins,allAtMost12:countsBelowOrAt12,fnv1aCountSequence:seq,firsts};
}

function independentlyVerify(n) {
  const fib=[1,2],cat=[1];while(fib.at(-1)+fib.at(-2)<=n-3)fib.push(fib.at(-1)+fib.at(-2));
  let num=2n,k=2;while(num<=BigInt(n-3)){cat.push(Number(num));num=num*BigInt(4*k+2)/BigInt(k+2);k++;}
  const bound=Math.floor(Math.sqrt(n));const comp=new Uint8Array(Math.floor(bound/2)+1);
  for(let p=3;p*p<=bound;p+=2){if(!comp[p>>1])for(let x=p*p;x<=bound;x+=p+p)comp[x>>1]=1;}
  const primes=[2];for(let p=3;p<=bound;p+=2)if(!comp[p>>1])primes.push(p);
  const shiftToPairs=new Map();for(let i=0;i<fib.length;i++){for(let j=0;j<cat.length;j++){const x=fib[i]+cat[j];if(n-x<3)continue;if(!shiftToPairs.has(x))shiftToPairs.set(x,[]);shiftToPairs.get(x).push([i+2,j+1]);}}
  const primeResiduals=[],properDivisors=[];let tested=0;
  for(const [shift,ix] of [...shiftToPairs].sort((a,b)=>a[0]-b[0])){const r=n-shift;let d=0;for(const p of primes){if(p*p>r)break;tested++;if(r%p===0){d=p;break;}}if(d){properDivisors.push([shift,d]);}else primeResiduals.push({shift,p:r,indexPairs:ix});}
  return {n,shiftCount:shiftToPairs.size,exactTripleCount:primeResiduals.reduce((s,w)=>s+w.indexPairs.length,0),primeResiduals,compositeCount:properDivisors.length,sieveBound:bound,trialPrimeCount:primes.length,trialDivisions:tested,properDivisors};
}

const names = ["milestone-three/certificate-166783506456973.json","milestone-three/certificate-923076444540835.json","milestone-heldout-three/certificate-436077899932483.json"];
const priorCxx = path.join(search,"milestone-ap-union/bulk_witness.cpp");
const cpp = process.argv.includes("--cpp");
const temp = cpp ? fs.mkdtempSync(path.join(os.tmpdir(),"cert-translation-")) : null;
let bin;
try {
  if(cpp){
    if(gitBlob(fs.readFileSync(priorCxx))!=="b8225b555bc8853041ab137a32f34fb777e925dc")throw Error("C++ source mismatch");
    bin=path.join(temp,"bulk_witness");
    cp.execFileSync("g++",["-std=c++20","-O3",priorCxx,"-lcrypto","-o",bin]);
  }
  const rows=[];
  for(const name of names){
    const seed=reconstructTarget(json(name)), plan=chooseTranslated(seed,exclusions), fam=plan.leader;
    const {first,m,r,total}=fam, shortlist=Array.from({length:total},(_,i)=>[0, first+i*m]);
    if(!shortlist.length || shortlist.some(([,n])=>n%1938===1921 || exclusions.some(o=>n>=o.lo&&n<=o.hi&&n%o.m===o.r))) throw Error("earlier progression overlap");
    const retained=seed.xs.filter(([shift,d])=>Number.isSafeInteger(d)&&m%d===0&&(r-shift)%d===0&&first-shift>d).length;
    if(retained!==fam.retained)throw Error("old proper factor count");
    if(!seed.witnesses.every(x=>fam.assign.some(([p,a])=>x%p===a&&first-x>p)))throw Error("seed witness survives");
    const cutoff=seed.n===923076444540835?12:18;
    const result=clipSelected({config:{upper:seed.hi},shortlist},cutoff);
    const histogram=result.histogramClippedOnlyForCountsAbove12;
    if(result.minDistinct>=cutoff)throw Error("increase cutoff for exact minimum");
    const check=result.winners.map(w=>{const z=independentlyVerify(w.n);if(z.exactTripleCount!==w.representationCount || z.primeResiduals.length!==w.distinctPrimeShifts)throw Error("independent trial division");return {n:w.n,exactTripleCount:z.exactTripleCount,distinctPrimeShifts:z.primeResiduals.length,certificate:z};});
    let cppReceipt=null;
    if(cpp) {
      const args=[seed.lo,seed.hi,r,m,32768,2,cutoff,"-"].map(String);
      const lines=cp.execFileSync(bin,args,{encoding:"utf-8",stdio:["ignore","pipe","inherit"]}).trim().split("\n");
      cppReceipt=JSON.parse(lines.at(-1));
      if(cppReceipt.whole_progression_checked!==total || cppReceipt.histogram_clamped.some((n,i)=>n!==(histogram[i]||0)))throw Error("independent C++ discrepancy");
    }
    rows.push({plan,cutoff,histogram,verifiedMinima:check,cppReceipt});
  }
  console.log(JSON.stringify(rows));
} finally {
  if(temp)fs.rmSync(temp,{recursive:true,force:true});
}
