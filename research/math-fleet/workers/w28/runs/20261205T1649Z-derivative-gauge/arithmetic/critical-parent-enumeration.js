'use strict';

/* Exact enumeration of the quarter-smooth, one-critical-prime Euler component.
   Run: node critical-parent-enumeration.js > critical-parent-enumeration.json
   Use --small to run only Q <= 625. Requires standard JavaScript BigInt. */

const SCALES = [64,100,128,196,250,256,289,400,625,1024,1600,2401,4096,6561,10000,16384];
const EXPONENTS = [[1,4],[17,64],[9,32]];
const BINS = [-4,-3,-2,-1,0,1,2,3];
const PRECISION = 96n;
const UNIT = 1n << PRECISION;
const DECIMALS = 10n ** 20n;

function gcd(a,b) {
  while (b) { const r=a%b; a=b; b=r; }
  return a;
}
function floorDiv(a,b) { return a>=0n ? a/b : -((-a+b-1n)/b); }
function ceilDiv(a,b) { return -floorDiv(-a,b); }
function primesTo(limit) {
  const composite = new Uint8Array(limit+1);
  for (let p=2;p*p<=limit;p++) if (!composite[p])
    for (let n=p*p;n<=limit;n+=p) composite[n]=1;
  const primes=[];
  for (let n=2;n<=limit;n++) if (!composite[n]) primes.push(n);
  return primes;
}
function integerPowerCutoff(H,num,den) {
  const z=BigInt(H)**BigInt(num);
  let c=Math.floor(H**(num/den));
  while (BigInt(c)**BigInt(den)>z) c--;
  while (BigInt(c+1)**BigInt(den)<=z) c++;
  return c;
}
function subsets(primes) {
  const out=[{m:1n,phi:1n}];
  for (const p of primes) {
    const n=out.length, P=BigInt(p);
    for (let i=0;i<n;i++) out.push({m:out[i].m*P,phi:out[i].phi*(P-1n)});
  }
  return out;
}
function lowerBound(ratios,A,B) {
  let lo=0,hi=ratios.length;
  while (lo<hi) {
    const mid=(lo+hi)>>>1,v=ratios[mid];
    if (v.phi*B<A*v.m) lo=mid+1; else hi=mid;
  }
  return lo;
}
function newBin() {
  return {count:0,weight:0n,integralCount:0,integralWeight:0n,
          unitCount:0,unitWeight:0n,threeCount:0,threeWeight:0n,best:null};
}
function addHit(bin,m,phi,p,Phi,L,k,defect) {
  const den=phi*(p-1n);
  const w=(Phi/phi)*(L/(p-1n));
  bin.count++; bin.weight+=w;
  if (k===1n || k===3n) {
    bin.integralCount++; bin.integralWeight+=w;
    if(k===1n){bin.unitCount++;bin.unitWeight+=w;}
    else {bin.threeCount++;bin.threeWeight+=w;}
  }
  if (!bin.best || den<bin.best.den || (den===bin.best.den && m<bin.best.m))
    bin.best={m,phi,p,k,defect,den};
}
function exactRows(Q,B,doBrute=false) {
  const H=BigInt(Q)**2n, q=BigInt(Q), pmax=BigInt(Math.floor(5*Q/4));
  const primes=primesTo(Math.max(B,Number(pmax)));
  const little=primes.filter(p=>p>=5&&p<=B), big=primes.filter(p=>p>=Q&&p<=Number(pmax));
  if (B>=Q || Q<64) throw Error('unsupported overlapping prime ranges or small Q');
  const primeMask=new Uint8Array(Number(pmax)+1);
  for(const p of big)primeMask[p]=1;
  let Phi=1n,L=1n;
  for(const p of little)Phi*=BigInt(p-1);
  for(const p of big){const v=BigInt(p-1);L=(L/gcd(L,v))*v;}
  const bins=BINS.map(newBin), split=Math.floor(little.length/2);
  const left=subsets(little.slice(0,split)), right=subsets(little.slice(split));
  right.sort((u,v)=>{const s=u.phi*v.m-v.phi*u.m;return s<0n?-1:s>0n?1:0;});
  const coarseLoN=(3n*H-16n)*pmax, coarseLoD=4n*H*(pmax-1n);
  const coarseHiN=(3n*H+16n)*q, coarseHiD=4n*H*(q-1n);
  let candidates=0,parentsWithHit=0;
  for(const a of left) {
    const first=lowerBound(right,coarseLoN*a.m,coarseLoD*a.phi);
    const limit=lowerBound(right,coarseHiN*a.m,coarseHiD*a.phi);
    for(let i=first;i<limit;i++) {
      candidates++;
      const m=a.m*right[i].m, phi=a.phi*right[i].phi, K=4n*phi-3n*m;
      const D=H*K, E=16n*m, N=4n*H*phi;
      if(D+E<=0n) continue;
      const lo=Number(ceilDiv(N,D+E)>q?ceilDiv(N,D+E):q);
      const top=D>E?(N-1n)/(D-E):pmax, hi=Number(top<pmax?top:pmax);
      let hit=false;
      for(let pp=lo;pp<=hi;pp++) if(primeMask[pp]) {
        const p=BigInt(pp), defect=p*K-4n*phi;
        const j=Number(floorDiv(H*defect,4n*m*p));
        if(j < -4 || j>=4) throw Error('inverse interval test failed');
        const reducedK=K/gcd(m,phi);
        addHit(bins[j+4],m,phi,p,Phi,L,reducedK,defect);
        hit=true;
      }
      if(hit)parentsWithHit++;
    }
  }
  if(doBrute) {
    const brute=BINS.map(newBin);
    for(const a of subsets(primes.filter(p=>p<=B))) for(const pp of big) {
      const p=BigInt(pp);
      const num=H*(4n*a.phi*(p-1n)-3n*a.m*p), den=4n*a.m*p;
      if(num< -4n*den || num>=4n*den)continue;
      let j=-4;
      while(num>=BigInt(j+1)*den)j++;
      if(a.m%2n===0n||a.m%3n===0n)throw Error('unexpected low prime');
      const K=4n*a.phi-3n*a.m;
      addHit(brute[j+4],a.m,a.phi,p,Phi,L,K/gcd(a.m,a.phi),num/H);
    }
    for(let i=0;i<bins.length;i++) for(const key of ['count','weight','integralCount','integralWeight','unitCount','threeCount'])
      if(brute[i][key]!==bins[i][key])throw Error('brute mismatch: '+i+' '+key);
  }
  if(bins[3].integralCount!==0)throw Error('integer inverse left obstruction violated');
  return {Q,H:Number(H),B,eligibleLowPrimes:little.length,criticalPrimes:big.length,
          parentSubsets:(1n<<BigInt(little.length)).toString(),candidates,parentsWithHit,
          commonOddsDenominator:Phi*L,bruteVerified:doBrute,bins};
}

/* Enclose V(H)=prod_{p<=H}(1-1/p) between integers times 2^-96.
   At each prime round downward and upward independently; there is no
   approximation to primality or to the discrete odds. */
function mertensEnclosures(scales) {
  const levels=[...new Set(scales.map(Q=>Q*Q))].sort((a,b)=>a-b);
  const last=levels[levels.length-1], small=primesTo(Math.floor(Math.sqrt(last)));
  let lower=UNIT,upper=UNIT,primeCount=0,start=2;
  const result={};
  for(const stop of levels) {
    for(let s=start;s<=stop;s+=262144) {
      const end=Math.min(stop,s+262143), flags=new Uint8Array(end-s+1);
      for(const p of small) {
        if(p*p>end)break;
        for(let n=Math.max(p*p,Math.ceil(s/p)*p);n<=end;n+=p) flags[n-s]=1;
      }
      for(let i=0;i<flags.length;i++)if(!flags[i]) {
        const p=BigInt(s+i);
        lower-=ceilDiv(lower,p);
        upper-=upper/p;
        primeCount++;
      }
    }
    result[stop]={lower,upper,primeCount};
    start=stop+1;
  }
  return result;
}
function decimal(integer) {
  return (integer/DECIMALS).toString()+'.'+(integer%DECIMALS).toString().padStart(20,'0');
}
function formatRow(raw,factor) {
  const D=raw.commonOddsDenominator, H=BigInt(raw.H);
  const pack=(w)=>[decimal(w*H*factor.lower*DECIMALS/(D*UNIT)),
                    decimal(ceilDiv(w*H*factor.upper*DECIMALS,D*UNIT))];
  const bins=raw.bins.map((v,i)=>({
    interval:[BINS[i],BINS[i]+1],hits:v.count,oddsNumerator:v.weight,
    normalizedMass:pack(v.weight),integralHits:v.integralCount,integralOddsNumerator:v.integralWeight,
    integralNormalizedMass:pack(v.integralWeight),reducedDefect1Hits:v.unitCount,
    reducedDefect1Numerator:v.unitWeight,reducedDefect3Hits:v.threeCount,
    reducedDefect3Numerator:v.threeWeight,largestContribution:v.best}));
  return {...raw,bins};
}
function run(scales=SCALES) {
  const factors=mertensEnclosures(scales),rows=[];
  for(const Q of scales) {
    const bs=new Map(),H=Q*Q;
    for(const [a,b] of EXPONENTS) {
      const B=integerPowerCutoff(H,a,b);
      if(B>137)continue;
      if(!bs.has(B))bs.set(B,[]);
      bs.get(B).push(a+'/'+b);
    }
    for(const [B,exponents] of bs) {
      const raw=exactRows(Q,B,Q<=625);
      const row=formatRow(raw,factors[H]);
      row.lowPrimeCutoffExponents=exponents;
      rows.push(row);
    }
  }
  return {schema:1,criticalBand:'Q <= p <= floor(5Q/4), H=Q^2',
    normalization:'H times the exact finite-prefix probability; each normalizedMass is an outward decimal enclosure of probability divided by h=1/H',
    cutoffCeiling:137,excludedLowPrimes:[2,3],mertensDenominator:UNIT,factors,rows};
}
const stringify=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?x.toString():x);
if(typeof module!=='undefined')module.exports={run,exactRows,mertensEnclosures,formatRow,stringify};
if(typeof require!=='undefined' && require.main===module) {
  const result=run(process.argv.includes('--small')?SCALES.filter(q=>q<=625):SCALES);
  process.stdout.write(stringify(result)+'\n');
}
