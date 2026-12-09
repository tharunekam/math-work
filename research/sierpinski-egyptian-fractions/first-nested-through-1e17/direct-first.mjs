import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {gzipSync} from 'node:zlib';

// The five-prime CRT enumerator is from W9061631 68d88e2902a7cfe060322eea8883c9069d03785c.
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

function nestedBank(keys, cap) {
 const divisor=(u,v)=>{while(v){const r=u%v;u=v;v=r}return u};
 function inverse(a,m) {if (m===1)return 0;let x=a,y=m,b=1,c=0;while(y){const q=Math.floor(x/y);[x,y]=[y,x-q*y];[b,c]=[c,b-q*c]}if(x!==1)throw Error("gcd");return (b%m+m)%m;}
 const buckets=new Map();
 for(let s=1;s<=cap;s++)for(let t=1;t<=cap;t++){
   const d=5*s*t-1,g=divisor(278460,d),c=-(5*t+1);
   if(c%g!==0)continue;
   const m=d/g;
   const r=((inverse((278460/g)%m,m)*(c/g))%m+m)%m;
   if(!buckets.has(m))buckets.set(m,new Map());
   const b=buckets.get(m); if(!b.has(r))b.set(r,[s,d]);
 }
 const b=[...buckets].sort((i,j)=>j[1].size/j[0]-i[1].size/i[0]||i[0]-j[0]);
 const uncovered=[], witnesses=[],families=new Map();
 for(const k of keys){let picked;for(const [m,rs] of b){const sd=rs.get(k%m);if(sd){picked=sd;break}}if(!picked){uncovered.push(k);continue}
   const [s,d]=picked,p=278460n*BigInt(k)+1n; if((BigInt(s)*p+1n)%BigInt(d)!==0n||BigInt(d+1)%(5n*BigInt(s))!==0n)throw Error("failed nested");
   const id=s+','+d; families.set(id,(families.get(id)||0)+1);witnesses.push([k,s,d]);}
 return {cap,uncovered,witnesses,families:[...families],moduli:b.length};
}

const [path,prefix]=process.argv.slice(2);
if(!path||!prefix) throw Error('Usage: node direct-first.mjs registered-R2.lean output-prefix');
const source=readFileSync(path);
const canonicalBlob=createHash('sha1').update('blob '+source.length+'\0').update(source).digest('hex');
if(canonicalBlob!=='2150a04f5e8de94335121fa6b1e97b2f2e2515d3') throw Error('Wrong registered reduction');
const parent=source.toString('utf8');
const low=1n, high=100000000000000000n;
const first=canonicalSurvivors(parent,high,low,[19,23,29,43,47]);
const second=canonicalSurvivors(parent,high,low,[19,23,31,37,41]);
if(first.indices.length!==second.indices.length||first.indices.some((k,i)=>k!==second.indices[i]))
 throw Error('Independent CRT enumeration disagrees');
const stratum=k=>278460n*BigInt(k)+1n<=1000000000000000n?'atMost1e15':'above1e15';
const stages=[],all=[];
let keys=first.indices;
for(const cap of [100,400,1150]) {
 const r=nestedBank(keys,cap);
 const counts={atMost1e15:0,above1e15:0};for(const [k] of r.witnesses)++counts[stratum(k)];
 stages.push({cap,covered:r.witnesses.length,counts,remaining:r.uncovered.length});
 for(const row of r.witnesses)all.push(row);
 keys=r.uncovered;
}
const final=new Map([[97696958200,2,"119057746084779"],[133297432075,1,"5879490094"],[216981582085,1,"219094"],[224254688631,2,"3989265058689"],[257811594860,1,"15505804714"],[260061366367,1,"1857997594"],[283149426203,1,"3970334"],[283314576628,6,"1340936719679879"]].map(([k,s,d])=>[k,[s,d]]));
for(const k of keys){if(!final.has(k))throw Error('Uncovered '+k);all.push([k,...final.get(k)]);}
all.sort((x,y)=>x[0]-y[0]);
const masks=[...parent.slice(parent.lastIndexOf('def H2 : Prop :='),parent.indexOf('theorem main : H1 → H2')).matchAll(/\((\d+),(\d+)\)/g)].map(m=>[BigInt(m[1]),BigInt(m[2])]);
if(masks.length!==25)throw Error('Wrong mask count');
let csv='k,s,d\n',maxS=0n,maxD=0n,maxF=0n;const families=new Set();
const bins={atMost1e15:0,above1e15:0};
for(let i=0;i<all.length;i++){
 const [k,ss,dd]=all[i],s=BigInt(ss),d=BigInt(dd),p=278460n*BigInt(k)+1n;
 if(k!==first.indices[i] || !(low<p&&p<=high) || !masks.every(([m,b])=>((b>>(p%m))&1n)===1n))throw Error('Key mismatch '+k);
 if(s<=0n||d<=0n||(s*p+1n)%d!==0n||(d+1n)%(5n*s)!==0n)throw Error('Nested divisors '+k);
 const q=(s*p+1n)/d,v=(d+1n)/(5n*s),x=q*v,F=5n*x-p;
 if(q<=0n||v<=0n||F<=0n||5n*x>3n*p||x%q||(q+1n)%F||q+1n!==s*F)throw Error('Direct weighted divisors '+k);
 csv+=k+','+s+','+d+'\n';families.add(s+','+d);++bins[stratum(k)];
 if(s>maxS)maxS=s;if(d>maxD)maxD=d;if(F>maxF)maxF=F;
}
if(all.length!==first.indices.length)throw Error('Missing certificates');
const out=Buffer.from(csv),zip=gzipSync(out,{level:9});writeFileSync(prefix+'.csv.gz',zip);
const hash=b=>createHash('sha256').update(b).digest('hex');
const report={canonicalBlob,exclusiveLower:String(low),inclusiveUpper:String(high),method:'A positive first nested divisor for every individual 25-mask input; x=qv, a=q, b=1.',rows:all.length,intervals:bins,firstMaskedInput:String(278460n*BigInt(first.indices[0])+1n),families:families.size,maxS:String(maxS),maxD:String(maxD),maxGap:String(maxF),crt:[first.metadata,second.metadata],stages,explicitTail:keys.map(k=>[k,...final.get(k)]),csvBytes:out.length,csvSHA256:hash(out),gzipBytes:zip.length,gzipSHA256:hash(zip),keySHA256:hash(first.indices.map(k=>k+'\n').join(''))};
writeFileSync(prefix+'.json',JSON.stringify(report,null,2)+'\n');console.log(JSON.stringify(report));
