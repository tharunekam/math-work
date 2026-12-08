import {readFileSync} from 'node:fs';
function canonicalSurvivors(parentSource, bound, exclusiveLower, wheelPrimes=[19,23,29,43,47]) {
  const stride = 278460n;
  const moduli = parentSource.slice(parentSource.lastIndexOf('def H2 : Prop :='))
    .match(/\(\[\(11,1594\)(.*?)\] : List \(ℕ × ℕ\)\)/s);
  if (!moduli || bound < 1n) throw Error('Canonical H2 mask list or bound missing');
  const kLast = Number((bound-1n)/stride);
  if (!Number.isSafeInteger(kLast)) throw Error('Index exceeds exact integer arithmetic');
  const tests = Array.from(moduli[0].matchAll(/\((\d+),(\d+)\)/g), row => {
    const q = Number(row[1]), m = BigInt(row[2]);
    const allowed = Uint8Array.from({length:q}, (_,k) =>
      Number((m >> ((stride*BigInt(k)+1n)%BigInt(q))) & 1n));
    return {q,allowed,hits:allowed.reduce((a,b)=>a+b,0)};
  });
  if(tests.length!==25 || new Set(tests.map(e=>e.q)).size!==25) throw Error('Unexpected extended mask list');
  let wheel=[0], period=1;
  for(const q of wheelPrimes) {
    const {allowed}=tests.find(t=>t.q===q), next=[];
    for(const r of wheel) for(let a=r;a<period*q;a+=period) if(allowed[a%q]) next.push(a);
    wheel=next; period*=q;
  }
  const tail=tests.filter(t=>!wheelPrimes.includes(t.q)).sort((a,b)=>a.hits/a.q-b.hits/b.q);
  const firstBand = Math.floor(Number(exclusiveLower/stride)/period);
  const bands=Math.floor(kLast/period)-firstBand+1, cap=(1n<<BigInt(bands))-1n;
  // For a fixed wheel residue r, bit t represents k=r+(firstBand+t)*period.
  // Each remaining congruence has period q in t. Repeat its q-bit block exactly.
  for(const test of tail) {
    const {q,allowed}=test, copies=Math.ceil(bands/q);
    const rep=((1n<<BigInt(copies*q))-1n)/((1n<<BigInt(q))-1n);
    test.band=Array.from({length:q},(_,r)=>{
      let pattern=0n;
      for(let t=0;t<q;t++) if(allowed[(r+(period%q)*t)%q]) pattern|=1n<<BigInt(t);
      return pattern*rep & cap;
    });
  }
  const indices=[];
  for(const r of wheel) {
    let bits=cap;
    for(const rule of tail) {
      bits &= rule.band[(r+(firstBand%rule.q)*(period%rule.q))%rule.q];
      if(bits===0n) break;
    }
    while(bits!==0n) {
      const low=bits&(-bits), bit=low.toString(2).length-1;
      const k=r+period*(firstBand+bit);
      if(k<=kLast && stride*BigInt(k)+1n>exclusiveLower) indices.push(k);
      bits^=low;
    }
  }
  indices.sort((a,b)=>a-b);
  for(let i=1;i<indices.length;i++) if(indices[i]<=indices[i-1]) throw Error('Overlapping wheel rows');
  return {indices,metadata:{bound:String(bound),stride:String(stride),indicesInFullInterval:kLast+1,canonicalMasks:tests.length,wheelPrimes,period,wheelResidues:wheel.length,bands,survivors:indices.length}};
}



export const offsets = [19,29,59,89,139,179,239,349,419,719,839,1259,2339,10709,3779,13259,2729,4679,5039,1019,359,19889,6299,7019,7559,1559,8819,1889,389,10079,2039,2099,11699,12239,509,13859,2939,15299,3119,3359,18719,18899,4079,269,13649,4409,1439,4759,5099,1619,1049,5669,5849,5879,1979,6719,449,7649,479,2699,8839,2879,9239,599,1949,10139];
const gcd=(a,b)=>b?gcd(b,a%b):a;
const divisors=u=>Array.from({length:u},(_,i)=>i+1).filter(d=>u%d===0);
export function multiOffset(indices, selected=offsets, trialLimit=997) {
  const primes=[];
  for(let q=2;q<=trialLimit;q++) if(primes.every(t=>q%t)) primes.push(q);
  let pool=indices, prior=0;
  const approaches=[];
  for(const m of selected) {
    if(!pool.length) break;
    if(m%5!==4 || !Array.from({length:Math.floor(Math.sqrt(m))-1},(_,i)=>i+2).every(q=>m%q)) throw Error('expected prime offset');
    const c=(m+1)/5,u=gcd(55692,c), divs=divisors(u), um=u%m, inv=[];
    inv[1]=1;for(let a=2;a<m;a++) inv[a]=(m-Math.floor(m/a)*inv[m%a]%m)%m;
    const cache=new Map(),next=[],hist={},examples=[];
    function choose(r,d) {
      const key=r*m+d; if(cache.has(key)) return cache.get(key);
      const n=r*inv[5*um%m]%m, e=n*inv[d]%m;
      const base=[1,d,e,n], residues=[], identities=new Int32Array(m).fill(-1);
      for(const v of base) for(const t of divs) {const h=t*v%m;identities[h]=residues.length;residues.push(h);}
      let found=null;
      for(let j=0;j<residues.length;j++){
        const b=residues[j], i=identities[(m-b)%m],k=identities[(m-r*b%m)%m];
        if(i>=0 || k>=0) {found=[i>=0?i:k,j,i<0];break;}
      }
      cache.set(key,found);return found;
    }
    let fixed=0,trial=0,compositeDivisor=0;
    for(const k of pool) {
      const p=278460n*BigInt(k)+1n, r=Number(p%BigInt(m));
      if(!r) {next.push(k);continue;}
      const N=(p+BigInt(m))/BigInt(5*u), RADIX=67108864n;
      if(N*BigInt(5*u)!==p+BigInt(m)) throw Error('inexact quotient');
      let high=Number(N/RADIX),low=Number(N%RADIX);
      if(!Number.isSafeInteger(high)) throw Error('large integer limb');
      const residues=new Map([[1,1n]]);
      let D=1n, how='fixed', witness=choose(r,1);
      for(const q of primes) {
        if(witness)break;
        while(!witness) {
          const residue=(high%q)*67108864+low;
          if(residue%q)break;
          high=Math.floor(high/q);low=residue/q;
          for(const [a,d] of [...residues]) {
            const dm=d*BigInt(q),b=a*(q%m)%m;
            if(!residues.has(b)) {const first=choose(r,b);
              if(first) {D=dm;witness=first;how=d===1n?'prime':'product';break;}
              residues.set(b,dm);
            }
          }
        }
      }
      if(!witness) {next.push(k);continue;}
      const bigD=D, X=BigInt(u)*N,M=BigInt(m), E=N/bigD;
      const values=[1n,bigD,E,N].flatMap(v=>divs.map(t=>BigInt(t)*v));
      const [i,j,weighted]=witness,a=values[i],b=values[j];
      if(N!==bigD*E || X%a || X%b || p>=5n*X || 5n*X>3n*p || (5n*X-p)!==M ||
        ((weighted?a+p*b:a+b)%M)) throw Error('unverified direct divisibility');
      if(how==='fixed')fixed++;else if(how==='prime')trial++;else compositeDivisor++;
      hist[r]=(hist[r]??0)+1;
      if(examples.length<3) examples.push({p:String(p),n:String(N),d:String(D),a:String(a),b:String(b),weighted});
    }
    const gained=pool.length-next.length;
    approaches.push({m,u,base_divisors:divs,received:pool.length,gained,fixed,trial,compositeDivisor,remaining:next.length,examples});
    prior+=gained;pool=next;
  }
  if(prior+pool.length!==indices.length)throw Error('census count');
  return {total:indices.length,witnesses:prior,remaining:pool.length,trialLimit,approaches,first_remaining:pool.slice(0,12).map(k=>String(278460n*BigInt(k)+1n))};
}
if(import.meta.url==='file://'+process.argv[1]) {
 const lo=BigInt(process.argv[3]??'1000000000000000'),hi=BigInt(process.argv[4]??'100000000000000000');
 const result=canonicalSurvivors(readFileSync(process.argv[2],'utf8'),hi,lo);
 console.log(JSON.stringify(multiOffset(result.indices),null,2));
}
