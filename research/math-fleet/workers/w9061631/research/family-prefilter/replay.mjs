import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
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



const [parentPath,bankPath,maskPath,summaryPath]=process.argv.slice(2);
const parent=readFileSync(parentPath,'utf8'), bank=JSON.parse(readFileSync(bankPath,'utf8')), data=JSON.parse(readFileSync(maskPath,'utf8')),summary=JSON.parse(readFileSync(summaryPath,'utf8'));
const hash=s=>createHash('sha256').update(s).digest('hex');
if(hash(parent)!=='fd62145056269decdeaa02dfdceaf705981980aa10e56d6e5701c68008d02544'||hash(JSON.stringify(bank))!=='c0c9d46f7067c8b40d3e3ebe2f0460f2c4234153ad4788e1c3ff0d96de2a4f58')throw Error('Unrecognized registered input or family bank');
const B=new Set(bank.map(row=>row.join(',')));
for(const rule of data){
  const Q=rule.period,mask=BigInt(rule.mask),bank=rule.coefficients;
  for(const [a,d,f] of bank)if(!B.has([a,d,f].join(','))||a<1||d<1||f<1||(5*a*a*d+1)%f)throw Error('Invalid member');
  rule.live=Uint8Array.from({length:Q},(_,r)=>{
    const hit=bank.some(([a,d,f])=>278460*Q%(5*a*d)===0&&(278460*r+1+f)%(5*a*d)===0);
    const survives=Number(mask>>BigInt(r)&1n);if(hit===Boolean(survives))throw Error('Uncertified bit at '+Q+','+r);return survives;
  });
  if(rule.live.reduce((x,y)=>x+y,0)!==Q-rule.excludedResidues)throw Error('Residue count');
}
const [a,b,c]=data.map(z=>z.live);const counts22=Array(22).fill(0),counts25=Array(25).fill(0);
for(let r=0;r<b.length;r++)counts22[r%22]+=b[r];for(let r=0;r<c.length;r++)counts25[r%25]+=c[r];
const crt=a.reduce((s,v,r)=>s+v*counts22[r%22]*counts25[r%25],0);
const independent=[0,0,0,0];for(let k=0;k<52514000;k++){
  const j=!a[k%3850]?0:!b[k%1936]?1:!c[k%3875]?2:3;independent[j]++;
}
if(crt!==5960864||crt!==independent[3])throw Error('Two whole-period enumerations disagree');
const totals=[0,0,0,0],shards=[];
for(let i=0;i<100;i++){
  const step=10n**17n,idx=canonicalSurvivors(parent,BigInt(i+1)*step,BigInt(i)*step).indices;
  if(hash(idx.join('\n')+'\n')!==summary.orderedHashes[i])throw Error('Index digest '+i);
  const count=[0,0,0,0];for(const k of idx){const j=!a[k%3850]?0:!b[k%1936]?1:!c[k%3875]?2:3;count[j]++;totals[j]++}shards.push(count);
}
console.log(JSON.stringify({fullPeriod:independent,exactCrtRemainder:crt,totals,shards}));
