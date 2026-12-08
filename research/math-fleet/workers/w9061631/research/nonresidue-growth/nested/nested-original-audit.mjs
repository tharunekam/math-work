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



function diagnose(parent, lower, upper) {
  const {indices} = canonicalSurvivors(parent,upper,lower);
  const primes = [];
  for (let q=3;q<=2000;q+=2) if (primes.every(v=>q%v!==0)) primes.push(q);
  const four = primes.filter(q=>q%4===3), nine=primes.filter(q=>q%9!==1);
  const fourteen=primes.filter(q=>q%14!==1), adaptive=primes.filter(q=>q%5!==1&&q!==5);
  const counts={masks:indices.length,small_p_factor:0,h4:0,h9:0,h14:0,adaptive_p1:0,adaptive_p5:0,adaptive_p2p5:0};
  const active=[],examples={};
  const reject=(type,p,q,den,r,condition)=>{
    if (!(r>0n && den%r===0n && condition)) throw Error(type+" failed at "+p);
    counts[type]++;
    if (!examples[type]) examples[type]={p:String(p),small_prime:q,divisor:String(r),denominator:String(den)};
  };
  for (const k of indices) {
    const p=278460n*BigInt(k)+1n;
    const small=primes.find(q=>(278460*(k%q)+1)%q===0);
    if (small){const r=BigInt(small);reject("small_p_factor",p,small,p,r,1n<r&&r<p);continue;}
    let closed=false;
    for(const [name,bank,c,div,rem] of [["h4",four,55692,5,4],["h9",nine,27846,10,9],["h14",fourteen,18564,15,14]]) {
      const q=bank.find(q=>(c*(k%q)+1)%q===0);
      if(q) {
        const val=(p+BigInt(div-1))/BigInt(div),r=BigInt(q);
        reject(name,p,q,val,r,name==="h4"?q%rem===3:q%rem!==1);closed=true;break;
      }
    }
    if(closed)continue;
    for(const [kind,val] of [["adaptive_p1",p+1n],["adaptive_p5",p+5n],["adaptive_p2p5",p*p+5n]]) {
      let r=0n,first3=0n,prime;
      for (const q of adaptive) {
        const v=BigInt(q);
        if(val%v!==0n)continue;
        if(q%5===4)r=v;
        else if(q%5===2)r=2n*v;
        else if(kind==="adaptive_p1")r=val/v;
        else if(first3)r=first3*v;
        else if(val%(v*v)===0n)r=v*v;
        else first3=v;
        if(r){prime=q;break;}
      }
      if(r) {reject(kind,p,prime,val,r,r%5n===4n);closed=true;break;}
    }
    if(!closed)active.push(String(p));
  }
  if(indices.length!==Object.entries(counts).filter(([k])=>k!=="masks").reduce((t,[_,v])=>t+v,0)+active.length)
    throw Error("accounting failure");
  return {exclusive_lower:String(lower),upper:String(upper),small_prime_cutoff:2000,counts,examples,remaining:active};
}

function nestedWitness(value,S=40,B=3500) {
  const p=BigInt(value), k=Number((p-1n)/278460n);
  if (!Number.isSafeInteger(k)||BigInt(k)*278460n+1n!==p)throw Error("not in base progression");
  const pm=m=>(278460*(k%m)+1)%m;
  for(let u=1;u<=S;u++) {
    const mod=5*u, a=pm(mod), req=mod-1;
    let inv;
    for(let t=1;t<mod;t++) if((t*a)%mod===1){inv=t;break;}
    const direct=[req,(mod-a)%mod];
    const comp=[(mod-u-1)%mod];
    if(inv)comp.push((mod-(u+1)*inv%mod)%mod);
    for(const [mirror,rs] of [[false,direct],[true,comp]]) for(const r of new Set(rs)) {
      for(let t=r||mod;t<=B;t+=mod) {
        if((u*pm(t)+1)%t!==0)continue;
        const h=BigInt(u),T=BigInt(t),n=h*p+1n,d=mirror?n/T:T;
        const plus=(d+1n)%(5n*h)===0n,weighted=(p+d)%(5n*h)===0n;
        if(n%d!==0n||n%T!==0n)throw Error("exact divisor defect");
        if(plus||weighted)return {s:u,t,mirror,d:String(d),kind:plus?"d+1":"p+d"};
      }
    }
  }
  return null;
}

const input=readFileSync(process.argv[2]);
const blob=createHash('sha1').update('blob '+input.length+'\0').update(input).digest('hex');
if(blob!=='2150a04f5e8de94335121fa6b1e97b2f2e2515d3')throw Error('Expected the exact registered R2 source');
const parent=input.toString('utf8'),out=[];
for(let i=1;i<=9;i++) {
  const low=BigInt(i)*10n**17n,high=low+10n**17n;
  const aa=canonicalSurvivors(parent,high,low),bb=canonicalSurvivors(parent,high,low,[23,43,29,19,59]);
  if(aa.indices.length!==bb.indices.length||aa.indices.some((x,j)=>x!==bb.indices[j]))throw Error('unequal CRT enumerations');
  const row=diagnose(parent,low,high),counts={},examples={},final=[];
  for(const p of row.remaining) {
    const w=nestedWitness(p,40,3500);
    if(!w) {
      const later=nestedWitness(p,250,50000);
      if(!later)throw Error('Unresolved denominator: '+p);
      final.push({p,...later});continue;
    }
    const key=(w.mirror?'complement':'direct')+' '+w.kind;
    counts[key]=(counts[key]??0)+1;
    if(!examples[key])examples[key]={p,...w};
  }
  delete row.remaining;
  out.push({...row,nested_counts:counts,nested_examples:examples,final});
}
if(out.reduce((a,r)=>a+r.counts.masks,0)!==1236464)throw Error('Incorrect total number of masks');
process.stdout.write(JSON.stringify({canonical_blob:blob,shards:out},null,2)+'\n');
