import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

// Enumerate from the registered parent, independently of the Lean leaf implementation.
function canonicalSurvivors(parentSource, bound) {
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
  const wheelPrimes=[19,23,29,43,47];
  let wheel=[0], period=1;
  for(const q of wheelPrimes) {
    const {allowed}=tests.find(t=>t.q===q), next=[];
    for(const r of wheel) for(let a=r;a<period*q;a+=period) if(allowed[a%q]) next.push(a);
    wheel=next; period*=q;
  }
  const tail=tests.filter(t=>!wheelPrimes.includes(t.q)).sort((a,b)=>a.hits/a.q-b.hits/b.q);
  const bands=Math.floor(kLast/period)+1, cap=(1n<<BigInt(bands))-1n;
  // For a fixed wheel residue r, bit t represents index k=r+t*period.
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
      bits &= rule.band[r%rule.q];
      if(bits===0n) break;
    }
    while(bits!==0n) {
      const low=bits&(-bits), bit=low.toString(2).length-1;
      const k=r+period*bit;
      if(k<=kLast) indices.push(k);
      bits^=low;
    }
  }
  indices.sort((a,b)=>a-b);
  for(let i=1;i<indices.length;i++) if(indices[i]<=indices[i-1]) throw Error('Overlapping wheel rows');
  return {indices,metadata:{bound:String(bound),stride:String(stride),indicesInFullInterval:kLast+1,canonicalMasks:tests.length,wheelPrimes,period,wheelResidues:wheel.length,bands,survivors:indices.length}};
}


if(process.argv.length!==4)throw Error('Usage: node replay-seek.mjs registered-R2.lean 17-or-18');
const parent=readFileSync(process.argv[2]),exp=Number(process.argv[3]);
if(![17,18].includes(exp))throw Error('The supported cutoff exponents are 17 and 18');
const hash=createHash('sha1').update('blob '+parent.length+'\0').update(parent).digest('hex');
if(hash!=='2150a04f5e8de94335121fa6b1e97b2f2e2515d3')throw Error('canonical parent changed');
const bound=10n**BigInt(exp),depth=exp===17?14:17, M=8952879122460n,rows=new Map();
const {indices}=canonicalSurvivors(parent.toString('utf8'),bound);
for(const k of indices){
  const n=1n+278460n*BigInt(k),r=Number(n%M),t=Number(n/M);
  if(!rows.has(r))rows.set(r,[]);
  rows.get(r).push(t)
}
let positions=0,halvings=0,probes=0,maximum=0,peak=0;
for(const times of rows.values()){
  let bits=0n;
  for(const t of times)bits|=1n<<BigInt(t);
  for(let i=times.length-1;i>=0;i--){
    let acc=0;
    for(let step=depth-1;step>=0;step--){
      const trial=acc+2**step;
      if((bits>>BigInt(trial))!==0n)acc=trial;
      probes++;
    }
    if(acc!==times[i])throw Error('wrong highest bit at '+times[i]);
    bits%=1n<<BigInt(acc);positions++;halvings+=acc;maximum=Math.max(maximum,acc);
  }
  if(bits!==0n)throw Error('unexhausted input');
  peak=Math.max(peak,times.length);
}
const expected=exp===17?[136897,11169,762662548]:[1373361,111695,76722777557];
if(positions!==expected[0]||maximum!==expected[1]||halvings!==expected[2])throw Error('Unexpected output census');
console.log(JSON.stringify({bound:bound.toString(),knownLiveRows:rows.size,positions,peakRow:peak,maxIndex:maximum,actualCheckedPrimitiveShifts:probes,originalLogicalLog2Halvings:halvings,depth},null,2));
