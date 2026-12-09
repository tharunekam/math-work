import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const [mode,parentPath,...options]=process.argv.slice(2);
const parent=readFileSync(parentPath,'utf8');
const hash=x=>createHash('sha256').update(x).digest('hex');
if(hash(parent)!=='fd62145056269decdeaa02dfdceaf705981980aa10e56d6e5701c68008d02544')throw Error('Registered R2 input SHA256 mismatch');
const m=parent.slice(parent.lastIndexOf('def H2 : Prop :=')).match(/\(\[\(11,1594\)(.*?)\] : List \(ℕ × ℕ\)\)/s);
const masks=[...m[0].matchAll(/\((\d+),(\d+)\)/g)].map(z=>[+z[1],z[2]]);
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


function makeVaughanRules(maximum,canonicalMasks) {
  const sieve=new Uint8Array(maximum+2);for(let i=2;i*i<=maximum+1;i++)if(!sieve[i])for(let k=i*i;k<=maximum+1;k+=i)sieve[k]=1;
  const masks=new Map(canonicalMasks.map(([p,b])=>[p,BigInt(b)]));
  const gcd=(a,b)=>b?gcd(b,a%b):a,inv=(a,m)=>{let u=a,v=m,x=1,y=0;while(v){const n=Math.floor(u/v);[u,v]=[v,u%v];[x,y]=[y,x-n*y]}return(x%m+m)%m};
  function divisors(n){const a=[];for(let d=1;d*d<=n;d++)if(n%d===0){a.push(d);if(d*d!==n)a.push(n/d)}return a.sort((a,b)=>a-b)}
  const C=278460,rows=[];
  for(let q=19;q<=maximum;q+=5){
    if(sieve[q]||C%q===0)continue;const h=(q+1)/5,cs=inv(C%q,q),mark=new Map();
    for(const r of divisors(h)){const ri=inv(r,q);
      for(const s of divisors(h/r)){if(gcd(r,s)!==1)continue;const a=(q-(s*ri)%q)%q;if(masks.has(q)&&!(masks.get(q)>>BigInt(a)&1n))continue;
        const kr=((a-1+q)*cs)%q;if(!mark.has(kr))mark.set(kr,[r,s,h/(r*s)]);}
    }
    const den=masks.has(q)?masks.get(q).toString(2).split("1").length-1:q;
    if(mark.size)rows.push({q,mark,effect:mark.size/den});
  }
  rows.sort((a,b)=>b.effect-a.effect||a.q-b.q);return rows;
}

function vaughanRange(parent,table,i,hash){
  const full=10n**17n,lower=BigInt(i)*full,upper=lower+full;const indices=canonicalSurvivors(parent,upper,lower).indices;
  let used=new Set(),large=0,count=0,probes=0,miss=[],blocks=[],chunk=[],worst=null;
  const tallies=new Map();
  for(const k of indices){if(k===0)continue;const n=278460n*BigInt(k)+1n;let done=false;
    for(const row of table){probes++;const a=k%row.q,tup=row.mark.get(a);if(!tup)continue;
      const [r,s,t]=tup.map(BigInt),q=BigInt(row.q),h=(r*n+s)/q,x=s*t*h,d=5n*x-n;
      if(!(q===5n*r*s*t-1n&&q*h===r*n+s&&d>0n&&3n*x<=n&&x%s===0n&&x%h===0n&&(s+h)%d===0n&&q*d===n+5n*s*s*t))throw Error('Invalid canonical weighted triple');
      if(!worst||n*BigInt(worst.offset)<d*BigInt(worst.n))worst={n:String(n),x:String(x),offset:String(d),q:row.q,r:Number(r),s:Number(s),t:Number(t)};
      used.add(row.q+','+a);large=Math.max(large,row.q);count++;tallies.set(row.q,(tallies.get(row.q)||0)+1);
      chunk.push(k+','+row.q+','+tup.join(',')+'\\n');if(chunk.length===1024){blocks.push(hash(chunk.join('')));chunk=[]}
      done=true;break;
    }if(!done)miss.push(k);
  }
  if(chunk.length)blocks.push(hash(chunk.join('')));
  return {shard:i,interval:[String(lower),String(upper)],canonicalIndices:indices.length,positive:indices.filter(v=>v!==0).length,
    usedSmallPrimeCover:count,unresolved:miss.map(String),distinctUsedConditions:used.size,largestUsedPrime:large,totalLookupCount:probes,
    weightedCertificateDigest:hash(blocks.join('\\n')),worstRelativeOffset:worst,primeUsage:[...tallies].sort((a,b)=>a[0]-b[0])};
}

function tailVaughan(indices,lo=100000,hi=10000000){
  const status=new Map();let open=indices.slice(),last=lo,probes=0;const sieve=new Uint8Array(hi+1);for(let p=2;p*p<=hi;p++)if(!sieve[p])for(let j=p*p;j<=hi;j+=p)sieve[j]=1;
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
  for(let q=lo+1;q<=hi && open.length;q++){if(q%5!==4||sieve[q])continue;const h=(q+1)/5;let div=[];for(let j=1;j*j<=h;j++)if(h%j===0){div.push(j);if(j*j!==h)div.push(h/j)}div.sort((a,b)=>a-b);
    const next=[];for(const k of open){probes++;const n=(278460*(k%q)+1)%q;let hit=false;
      for(const r of div){const s=(q-r*n%q)%q;if(s>0&&h%(r*s)===0&&gcd(r,s)===1){status.set(k,[q,r,s,h/(r*s)]);hit=true;break}}
      if(!hit)next.push(k);
    }open=next;last=q;
  }
  return{status,open,last,probes};
}
if(mode==='range'){
  const table=makeVaughanRules(100000,masks),[from,end]=options.map(Number),rows=[];
  if(!(0<=from&&from<end&&end<=100))throw Error('Invalid shard boundaries');
  for(let i=from;i<end;i++)rows.push(vaughanRange(parent,table,i,hash));
  console.log(JSON.stringify({from,end,rows},null,2));
}else if(mode==='tail'){
  const rows=options.flatMap(file=>JSON.parse(readFileSync(file,'utf8')).rows).sort((a,b)=>a.shard-b.shard);
  if(rows.length!==100||rows.some((r,i)=>r.shard!==i))throw Error('Incomplete first-stage shards');
  const missing=rows.flatMap(z=>z.unresolved.map(Number)),v=tailVaughan(missing,100000,15000000),witnesses=[];
  for(const [k,tuple] of v.status){
    const [q,r,s,t]=tuple.map(BigInt),n=278460n*BigInt(k)+1n,h=(r*n+s)/q,x=s*t*h,d=5n*x-n;
    if(!(q===5n*r*s*t-1n&&q*h===r*n+s&&d>0n&&3n*x<=n&&x%s===0n&&x%h===0n&&(s+h)%d===0n&&q*d===n+5n*s*s*t))throw Error('Invalid residual weighted witness');
    witnesses.push({index:String(k),n:String(n),q:Number(q),r:Number(r),s:Number(s),t:Number(t),k:String(h),x:String(x),offset:String(d)});
  }
  witnesses.sort((a,b)=>Number(a.index)-Number(b.index));
  console.log(JSON.stringify({maskStagePositive:rows.reduce((a,r)=>a+r.positive,0),earlyCoverage:rows.reduce((a,r)=>a+r.usedSmallPrimeCover,0),remaining:missing.length,maximumSearchedPrime:v.last,uncovered:v.open.map(String),witnesses},null,2));
}else throw Error('Expected mode range or tail');
