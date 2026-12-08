import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

// The wheel enumeration is from W9061627 canonical-sieve.mjs, Git blob 40efd27a342018acf74a630e0f218fc3fb705295.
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


function buildGroupedDispatch(source, layout) {
  const start=source.indexOf("private def families"), end=source.indexOf("private def validFamily",start);
  const bank=[...source.slice(start,end).matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(m=>m.slice(1).map(Number));
  if(bank.length!==859)throw Error("Expected the original 859 families");
  const stride=278460;
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
  function inverse(a,m){let [r,t,R,T]=[a,1,m,0];while(R){const q=Math.floor(r/R);[r,R]=[R,r-q*R];[t,T]=[T,t-q*T]}return ((t%m)+m)%m}
  const rules=bank.map(([a,d,f],index)=>{
    const m=5*a*d,g=gcd(m,stride),q=m/g;
    if((1+f)%g)throw Error("unreachable family");
    const r=(q-(((1+f)/g)%q)*inverse((stride/g)%q,q)%q)%q;
    if((1+f+stride*r)%m)throw Error("bad progression");
    return {id:index+1,m,q,r,a,d,f}
  });
  const hex=x=>"0x"+x.toString(16);
  function pack(fields,width){let x=0n;for(let i=fields.length-1;i>=0;--i)x=(x<<BigInt(width))+BigInt(fields[i]);return x}
  const bankWord=pack([0n,...bank.map(([a,d,f])=>{
    if(a>=4096 || d>=2048 || f>=524288)throw Error("field width");
    return BigInt(a)+(BigInt(d)<<12n)+(BigInt(f)<<23n)
  })],42);
  const rows=[],printed=[];
  for(const [k,Q] of layout.entries()){
    const ids=new Uint16Array(Q);
    for(const h of rules)if(Q%h.q===0)
      for(let r=h.r;r<Q;r+=h.q)if(!ids[r])ids[r]=h.id;
    if(k<12){
      const local=[0,...new Set([...ids].filter(v=>v))];
      const width=Math.ceil(Math.log2(local.length)), index=new Map(local.map((v,i)=>[v,i]));
      const bits=pack([...ids].map(i=>index.get(i)),width), words=pack(local,10);
      rows.push({Q,width,bits,words,dense:true});
      printed.push(".dense "+Q+" "+width+" "+hex(bits)+" "+hex(words));
    }else{
      let mask=0n;const entries=[];
      for(let r=0;r<Q;r++)if(ids[r]){mask|=1n<<BigInt(r);entries.push([r,ids[r]])}
      rows.push({Q,mask,entries,dense:false});
      printed.push(".sparse "+Q+" "+hex(mask)+" ["+entries.map(([r,i])=>"("+r+","+i+")").join(",")+"]");
    }
  }
  const core=[
    "private inductive HintRow where",
    "  | dense (q width cells dictionary : ℕ)",
    "  | sparse (q mask : ℕ) (entries : List (ℕ × ℕ))",
    "",
    "private def hintRows : List HintRow := [",
    "  "+printed.join(",\n  ")+"]",
    "",
    "private def findId (r : ℕ) : List (ℕ × ℕ) → ℕ",
    "  | [] => 0",
    "  | (s,id) :: rest => if s=r then id else findId r rest",
    "",
    "private def hintId (k : ℕ) : HintRow → ℕ",
    "  | .dense q width cells dictionary =>",
    "    let ix := (cells >>> (width*(k%q))) % 2^width",
    "    (dictionary >>> (10*ix)) % 1024",
    "  | .sparse q mask entries =>",
    "    let r := k%q",
    "    if (mask >>> r)%2=1 then findId r entries else 0",
    "",
    "private def witnessBank : ℕ := "+hex(bankWord),
    "",
    "private def decodeFamily (id : ℕ) : ℕ × ℕ × ℕ :=",
    "  let x := (witnessBank >>> (42*id)) % 2^42",
    "  (x%4096,(x>>>12)%2048,x>>>23)",
    "",
    "set_option maxRecDepth 20000 in",
    "set_option maxHeartbeats 40000000 in",
    "private theorem decoded_bank : (List.range 859).map (fun i => decodeFamily (i+1)) = families := by",
    "  decide +kernel",
    "",
    "private def matchesHint (n : ℕ) (row : HintRow) : Bool :=",
    "  let id := hintId (n/278460) row",
    "  decide (0<id ∧ id≤859) && fits n (decodeFamily id)",
    "",
    "def good (n : ℕ) : Bool := decide (n=1) || hintRows.any (matchesHint n)",
    "",
    "private lemma good_cases {n : ℕ} (hgood : good n = true) :",
    "    n=1 ∨ families.any (fits n) = true := by",
    "  have h : n=1 ∨ hintRows.any (matchesHint n) = true := by",
    "    simpa only [good,Bool.or_eq_true,decide_eq_true_eq] using hgood",
    "  rcases h with h | h",
    "  · exact Or.inl h",
    "  · obtain ⟨row,_,hit⟩ := List.any_eq_true.mp h",
    "    let id := hintId (n/278460) row",
    "    have hh : (0<id ∧ id≤859) ∧ fits n (decodeFamily id) = true := by",
    "      simpa only [matchesHint,id,Bool.and_eq_true,decide_eq_true_eq] using hit",
    "    have hpos := hh.1.1",
    "    have hbound := hh.1.2",
    "    have hm : decodeFamily ((id-1)+1) ∈ (List.range 859).map (fun i => decodeFamily (i+1)) :=",
    "      List.mem_map.mpr ⟨id-1,List.mem_range.mpr (by omega),rfl⟩",
    "    rw [decoded_bank,show (id-1)+1 = id by omega] at hm",
    "    exact Or.inr (List.any_eq_true.mpr ⟨decodeFamily id,hm,hh.2⟩)"
  ].join("\n");
  const old="def good (n : ℕ) : Bool := decide (n = 1) || families.any (fits n)";
  const consumer="simpa only [good, Bool.or_eq_true, decide_eq_true_eq] using hg";
  if(source.split(old).length!==2 || source.split(consumer).length!==3)throw Error("source drift");
  const variant=source.replaceAll(consumer,"exact good_cases hg").replace(old,core);
  return {variant,rows,bank,bankWord}
}

const layout=[3850,4048,2375,3410,3509,655,2010,3058,2035,955,3835,211,193,173,223,167,151,163,137,415,157,485,149,227,271,817,179,565,313,263,199,265,241,269,725,283,233,229,239,257,779,635,251,281,517,277,431,197,713,311,451,347,146,529,457,671,395,785,1159,571,359,307,337,215,445,293,331,353,464,181,509,535,487,367,467,421,499,1357,389,583,761,1333,379,409,373,479,349,643,503,691,859,737,2255,551,463,593,443,587,577,739,967,727,601,617,365,1349,661,317,401,449,439,563,491,673,809,907,995,647,641,821,613,773,751,1147,1121,733,971,803,226,605,531,3685,1369,1082,397,383,419,745,545,797,607,757,719,709,625,1153,1439,1069,461,1367,1151,941,2237,557,913,1189,1231,811,881,947,877,394,887,823,1111,1447,619,965,1117,1283,548,1123,743,1297,677,2369,1129,1523,1427,1061];
if(process.argv.length!==5)throw Error('Usage: node grouped-dispatch.mjs original-proof.lean registered-R2.lean output-proof.lean');
const [sourcePath,parentPath,outputPath]=process.argv.slice(2);
const source=readFileSync(sourcePath),parent=readFileSync(parentPath);
const hex=(type,s)=>createHash(type).update(s).digest('hex');
function gitsha(data){return createHash('sha1').update('blob '+data.length+'\0').update(data).digest('hex')}
if(gitsha(source)!=='9c78093bf412e4fa2a8687225d213d55b94c8525'||gitsha(parent)!=='2150a04f5e8de94335121fa6b1e97b2f2e2515d3')throw Error('Pinned input mismatch');
const {variant,rows,bankWord}=buildGroupedDispatch(source.toString('utf8'),layout);
const {indices}=canonicalSurvivors(parent.toString('utf8'),100000000000000000n);
let probes=0,covered=0;
for(const k of indices){
  if(k===0)continue;
  const n=1n+278460n*BigInt(k);
  let found=false;
  for(const row of rows){
    probes++;
    const r=k%row.Q;
    let id=0;
    if(row.dense) {
      const j=(row.bits>>BigInt(row.width*r))%(1n<<BigInt(row.width));
      id=Number((row.words>>(10n*j))%1024n);
    } else if((row.mask>>BigInt(r))%2n){
      id=row.entries.find(([v])=>v===r)[1];
    }
    if(!id)continue;
    const w=(bankWord>>BigInt(42*id))%(1n<<42n);
    const a=w%4096n,d=(w>>12n)%2048n,f=w>>23n;
    if(a<=0n || d<=0n || f<=0n || (n+f)%(5n*a*d)!==0n ||
       (5n*a*a*d+1n)%f!==0n || 10n*a*a*d>56121610n || f>491934n)throw Error('Invalid decoded witness for '+n);
    found=true;covered++;break;
  }
  if(!found)throw Error('Uncovered survivor '+n);
}
if(covered!==136896||probes!==293918)throw Error('Unexpected coverage');
const data=Buffer.from(variant,'utf8');
writeFileSync(outputPath,data);
console.log(JSON.stringify({range:"100000000000000000",rows:rows.length,covered,probes,bytes:data.length,gitBlob:gitsha(data),sha256:hex('sha256',data)},null,2));
