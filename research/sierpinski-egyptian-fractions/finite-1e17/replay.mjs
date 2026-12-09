import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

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

function checkFamilies(parentSource,leanSource) {
  const m=leanSource.match(/private def families : List \(ℕ × ℕ × ℕ\) :=\s*\[([^\]]+)\]/);
  if(!m) throw Error("Family table missing");
  const rules=Array.from(m[1].matchAll(/\((\d+),(\d+),(\d+)\)/g), r=>{
    const [a,d,f]=r.slice(1).map(BigInt), M=5n*a*d, F=5n*a*a*d+1n;
    if(a===0n||d===0n||f===0n||F%f)throw Error("Invalid family parameters");
    return {a,d,f,M,e:F/f};
  });
  const {indices,metadata}=canonicalSurvivors(parentSource,100000000000000000n);
  let covered=0, probes=0, weighted=0, ordered=0;
  let minP=null, minGap=null, maxOffset=0n;
  const occupied=new Map();
  for(const k of indices){
    const p=278460n*BigInt(k)+1n, residue=p%8952879122460n;
    occupied.set(residue,(occupied.get(residue)||0)+1);
    if(p===1n)continue;
    let found=false;
    for(const {a,d,f,M,e} of rules){
      probes++;
      if((p+f)%M)continue;
      const v=(p+f)/M,h=v*e-a;
      const x=a*h*d*p,y=a*v*d,z=h*v*d;
      if(x<=0n||y<=0n||z<=0n||5n*x*y*z!==p*(x*y+x*z+y*z))throw Error("Failed positive fraction at "+p);
      // Put the three actual denominators in increasing order, using Y as the first.
      // Check the two divisors of Y and the weighted multiple as integer equalities.
      if(!(y<z && z<x)) throw Error("Unordered denominators at "+p);
      if(!(p<5n*y && 5n*y<=3n*p && 5n*y-p===f &&
           y%v===0n && y%a===0n && v+p*a===f*h))
        throw Error("Invalid bounded weighted-divisor certificate at "+p);
      minP=minP===null || p<minP?p:minP;
      const gap=z-y;
      minGap=minGap===null || gap<minGap?gap:minGap;
      if(f>maxOffset)maxOffset=f;
      ordered++;weighted++;
      covered++;found=true;break;
    }
    if(!found)throw Error("Uncovered denominator "+p);
  }
  const maxMultiplicity=Array.from(occupied.values()).reduce((a,b)=>Math.max(a,b),0);
  if(maxMultiplicity>32)throw Error("Exceeded the Lean set-bit enumerator bound");
  return {sieve:metadata,nonunit_fractions:covered,unit:indices.includes(0)?1:0,positive_families:rules.length,
          tested_divisibilities:probes,occupied_remainders:occupied.size,max_positions_per_remainder:maxMultiplicity,
          ordered_triples:ordered,bounded_weighted_divisor_certificates:weighted,
          least_nonunit:String(minP),largest_selected_offset:String(maxOffset),
          least_gap_between_first_two:String(minGap),
          index_lines:indices.join("\n")+"\n"};
}

if(process.argv.length!==4)throw Error("Usage: node replay.mjs registered-R2.lean RangeSeventeen.lean");
const hash=s=>createHash("sha256").update(s).digest("hex");
const registered=readFileSync(process.argv[2],"utf8"), lean=readFileSync(process.argv[3],"utf8");
if(hash(registered)!=="fd62145056269decdeaa02dfdceaf705981980aa10e56d6e5701c68008d02544"||hash(lean)!=="972c149e2d385ba5bf3ead79f34c0002b24b30e75f7df2b085234e11b803f5e1")throw Error("Unexpected input source");
const {index_lines,...facts}=checkFamilies(registered,lean);
console.log(JSON.stringify({...facts,indices_sha256:hash(index_lines)},null,2));
