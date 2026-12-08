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



export const allowedPrimeClasses = [1,2,7,8,10,11,12];
export function buildRows() {
  const rows={};
  for(const p of allowedPrimeClasses) {
    const allowed=[];
    for(let d=1;d<19;d++) {
      const e=Array.from({length:18},(_,i)=>i+1).find(v=>d*v%19===p);
      const bases=[1,d,e,d*e], entries=bases.flatMap(v=>[v,2*v,4*v]);
      if(!entries.some(a=>entries.some(b=>(a+b)%19===0 || (a+p*b)%19===0))) allowed.push(d);
    }
    rows[p]=allowed;
  }
  return rows;
}
export function classify(indices, limit=997) {
  const rows=buildRows(), totals={}, samples={};
  const primes=[];
  for(let q=2;q<=limit;q++) if(primes.every(p=>q%p!==0)) primes.push(q);
  for(const k of indices) {
    const p=278460n*BigInt(k)+1n;
    const n=13923*k+1;
    if (!Number.isSafeInteger(n) || 20n*BigInt(n)!==p+19n) throw Error('unsafe quotient');
    const r=Number(p%19n),allowed=rows[r];
    const t=totals[r]??={total:0,witness:0,firstPrimeOnly:0};
    t.total++;
    let rem=n, divisors=new Map([[1,1]]), witness=0, firstPrime=false;
    for(const q of primes) {
      if(rem%q) continue;
      if(!allowed.includes(q%19)) {witness=q;firstPrime=true;break;}
      while(rem%q===0 && !witness) {
        rem/=q;
        for(const [a,d] of [...divisors]) {
          const b=a*(q%19)%19, dm=d*q;
          if(!allowed.includes(b)) {witness=dm;break;}
          if(!divisors.has(b)) divisors.set(b,dm);
        }
      }
      if(witness) break;
    }
    if(!witness) continue;
    t.witness++; t.firstPrimeOnly+=Number(firstPrime);
    const D=BigInt(witness),E=BigInt(n)/D, x=4n*BigInt(n);
    if(D*E!==BigInt(n)) throw Error('invalid d');
    const vals=[1n,D,E,D*E].flatMap(a=>[a,2n*a,4n*a]);
    let pair;
    for(const a of vals) {for(const b of vals) {
      const u=(a+b)%19n===0n,w=(a+p*b)%19n===0n;
      if(u||w){pair={a:String(a),b:String(b),weighted:!u};break;}
    } if(pair) break;}
    if(!pair || x%BigInt(pair.a) || x%BigInt(pair.b) || 5n*x-p!==19n || 5n*x>3n*p) throw Error('invalid H2 witness');
    if(!samples[r]) samples[r]={p:String(p),k,n:String(n),d:String(witness),x:String(x),...pair};
  }
  return {rows,limit,primes:primes.length,amount:indices.length,totals,samples};
}
if (import.meta.url === 'file://' + process.argv[1]) {
  const parent = readFileSync(process.argv[2], 'utf8');
  const lo=BigInt(process.argv[3] ?? '1000000000000000'), hi=BigInt(process.argv[4] ?? '100000000000000000');
  const survivors=canonicalSurvivors(parent,hi,lo);
  const result=classify(survivors.indices); result.range=[String(lo),String(hi)]; result.census=survivors.metadata;
  console.log(JSON.stringify(result,null,2));
}
