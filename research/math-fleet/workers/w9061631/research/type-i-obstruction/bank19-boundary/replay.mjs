import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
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



function checkWeightedOrdered(p, row) {
  const [a,d,f]=row.map(BigInt), m=5n*a*d, t=5n*a*a*d+1n;
  if (!(a>0n && d>0n && f>0n && t%f===0n && (p+f)%m===0n)) throw Error('Bad Type-I factorization for '+p);
  const e=t/f,v=(p+f)/m,h=v*e-a,x=a*v*d,y=h*v*d,z=a*h*d*p;
  if (!(0n<x && x<y && y<z && 5n*x*y*z===p*(x*y+x*z+y*z) &&
      p<5n*x && 5n*x<=3n*p && x%a===0n && x%v===0n && 5n*x-p===f && v+p*a===f*h))
    throw Error('Ordered Egyptian or weighted-divisor identity failed for '+p);
}

const [parentFile,bankFile,factsFile]=process.argv.slice(2);
const hash=x=>createHash('sha256').update(x).digest('hex');
const parent=readFileSync(parentFile,'utf8'),bank=JSON.parse(readFileSync(bankFile,'utf8')),facts=JSON.parse(readFileSync(factsFile,'utf8'));
if(hash(parent)!=='fd62145056269decdeaa02dfdceaf705981980aa10e56d6e5701c68008d02544'||hash(JSON.stringify(bank))!=='c0c9d46f7067c8b40d3e3ebe2f0460f2c4234153ad4788e1c3ff0d96de2a4f58')throw Error('Pinned inputs changed');
const lo=10n**19n,p=BigInt(facts.prime),list=canonicalSurvivors(parent,p,lo).indices;
const independent=canonicalSurvivors(parent,p,lo,[23,43,29,19,59]).indices;
if(list.length!==75454||list.length!==independent.length||list.some((k,i)=>k!==independent[i]))throw Error('Interval mismatch');
let hits=0;for(const k of list){const n=278460n*BigInt(k)+1n;const rule=bank.find(([a,d,f])=>(n+BigInt(f))%BigInt(5*a*d)===0n);if(rule){if(n===p)throw Error('Endpoint already covered');checkWeightedOrdered(n,rule);hits++}else if(n!==p)throw Error('Earlier miss at '+n)}
if(hits!==75453||278460n*BigInt(list.at(-1))+1n!==p)throw Error('Final index');
function pow(x,n){let z=1n;while(n){if(n&1n)z=z*x%p;x=x*x%p;n>>=1n}return z}
function isSmallPrime(q){if(q<2)return false;for(let d=2;d*d<=q;d++)if(q%d===0)return false;return true}
const factors=facts.pMinusOneFactors;if(!factors.every(isSmallPrime)||factors.reduce((m,q)=>m*BigInt(q),1n)!==p-1n)throw Error('Incomplete factorization');
const g=BigInt(facts.lucasBase);if(pow(g,p-1n)!==1n||[...new Set(factors)].some(q=>pow(g,(p-1n)/BigInt(q))===1n))throw Error('Lucas verification failed');
checkWeightedOrdered(p,facts.verifiedNewTypeI.slice(1,4));
const indexDigest=hash(list.join('\n')+'\n');
if(indexDigest!==facts.survivingIndexLinesSHA256)throw Error('Ordered index digest mismatch');
console.log(JSON.stringify({prime:String(p),priorSurvivors:hits,families:bank.length,orderedIndexLinesSHA256:indexDigest,newFamily:facts.verifiedNewTypeI}));
