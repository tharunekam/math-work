const LIMIT = 10n ** 21n;
const GOALS = [2, 6, 14, 18, 22, 26, 34, 38, 42, 46, 54, 58, 62];
const CORES = new Map(Object.entries({
  14: [11,13], 18: [17], 22: [7,13,19], 26: [13,17,23],
  34: [7,11,31], 38: [7,11,29,37], 42: [11,13,29,41],
  46: [7,11,19,37,43], 54: [11,17,23,41,53], 58: [7,19,31],
  62: [13,23,31,49,53,59,61]
}).map(([d, values]) => [Number(d), values.map(BigInt)]));

if (process.argv.includes('--all-witnesses')) {
  const {allWitnessRows}=await import('./all-witnesses.mjs');
  CORES.clear();
  for (const [d, rows] of allWitnessRows()) CORES.set(d,rows.map(([k])=>BigInt(k)));
}

function primesThrough(top) {
  const composite = new Uint8Array(top + 1);
  for (let p = 2; p*p <= top; p++) {
    if (!composite[p]) for (let n=p*p; n<=top; n+=p) composite[n]=1;
  }
  return Array.from({length:top-1}, (_,i)=>i+2).filter(p=>!composite[p]).map(BigInt);
}

const PRIMES = primesThrough(7001);
const STRIDE = process.argv.includes('--stride') ? 16 : 0;
const PRIME_PRODUCTS = STRIDE ? Array.from({length:Math.ceil(PRIMES.length/STRIDE)},(_,j)=>
  PRIMES.slice(j*STRIDE,(j+1)*STRIDE).reduce((product,p)=>product*p,1n)) : [];
function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }

function inverse(a,m) {
  let p=1n, q=0n, r=a, s=m;
  while (s) {
    const k=r/s;
    [r,s]=[s,r%s];
    [p,q]=[q,p-k*q];
  }
  if (r!==1n) throw new Error('Noninvertible reduced cofactor coefficient');
  return (p%m+m)%m;
}

function isqrt(n) {
  if (n<2n) return n;
  let high=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  while (true) {
    const low=(high+n/high)/2n;
    if(low>=high)return high;
    high=low;
  }
}

function peel(p,r) {
  let geo=1n;
  while (r%p===0n) { r/=p; geo=geo*p+1n; }
  return [r,geo];
}

function rejectTail(m,r,z,lo,stats) {
  ++stats.tailChecks;
  if (r<lo**BigInt(m) || z<=r || r%2n===0n) return true;
  if (m===1) {
    const d=z-r, p=(z-1n)/d;
    if ((z-1n)%d || p<lo || p>r || p<2n) return true;
    return peel(p,r)[0]!==1n;
  }
  if (m===2) {
    const b=z-r-1n;
    if (b*b>=4n*r) {
      const D=b*b-4n*r, q=isqrt(D);
      if(q*q===D && (b-q)%2n===0n && (b-q)/2n>=lo)return false;
    }
  }
  for (let i=0;i<PRIMES.length;i++) {
    const p=PRIMES[i];
    ++stats.smallPrimeVisits;
    if (r<p**BigInt(Math.max(3,m)))return true;
    if (r%p!==0n) {
      if (STRIDE && i%STRIDE===0 && i+STRIDE<=PRIMES.length) {
        stats.blockGcd=(stats.blockGcd||0)+1;
        if (gcd(r,PRIME_PRODUCTS[i/STRIDE])===1n) i+=STRIDE-1;
      }
      continue;
    }
    if (p<lo)return true;
    const [rest,geo]=peel(p,r);
    return z%geo!==0n || rejectTail(m-1,rest,z/geo,p+1n,stats);
  }
  throw new Error('Small-factor table exhausted');
}

function requiredTwo(lo,m,top) {
  if (lo<=1n) return 1n;
  let cut=lo**BigInt(m+1);
  for (let j=m;j>0;j--,cut*=lo) if(top<cut) return 1n<<BigInt(j);
  return 1n;
}

function viable(a,s,i,m) {
  let prod=1n, den=1n;
  for (let j=i;j<i+m;j++) {
    const p=PRIMES[j];
    if(p===undefined)throw new Error('Prime-floor table exhausted');
    prod*=p; den*=p-1n;
  }
  return a*prod<LIMIT && 2n*a*den<s*prod;
}

function collect(threshold, known=null) {
  const rows=[], parts=[];
  const stats={nodes:0, crtNodes:0, tailChecks:0, smallPrimeVisits:0, hit:0};
  function visit(m,a,s,i,ds,root=false) {
    const key=String(a);
    if (known && !root && known.has(key)) {
      const row=known.get(key);
      if (row.s!==String(s)||row.m!==m||row.i!==i||String(row.ds)!==String(ds))
        throw new Error('Marker illegally aliased a different branch');
      ++stats.hit;
      return 1;
    }
    ++stats.nodes;
    let cost=1;
    if (a<LIMIT && s<2n*a) {
      const g=gcd(s,2n*a);
      const open=ds.filter(d=>BigInt(d)%g===0n&&!(CORES.get(d)||[]).some(p=>a%p===0n));
      if (open.length) {
        const top=(LIMIT-1n)/a;
        let den=s;
        if (process.argv.includes('--two-budget')) {
          const lifted=s*requiredTwo(PRIMES[i],m,top);
          if (gcd(lifted,2n*a)===g) den=lifted;
        }
        const mod=den/g;
        if (m>1 && top/mod<=16n) {
          ++stats.crtNodes;
          const inv=inverse(2n*a/g,mod);
          for (const d of open) {
            const delta=BigInt(d);
            let r=(mod-(delta/g*inv)%mod)%mod;
            if (!r)r=mod;
            for(;r<=top;r+=mod) {
              if (!rejectTail(m,r,(2n*a*r+delta)/s,PRIMES[i],stats))
                throw new Error('Unrejected cofactor for prefix '+a+' excess '+d);
            }
          }
        } else {
          if(m<=1)throw new Error('Unclosed terminal node');
          for (let j=i;viable(a,s,j,m);j++) {
            const p=PRIMES[j], next=PRIMES[j+1];
            for(let pp=p,geo=p+1n;;pp*=p,geo=geo*p+1n) {
              const aa=a*pp,ss=s*geo;
              if(aa>=LIMIT || ss>=2n*aa || aa*next**BigInt(m-1)>=LIMIT)break;
              if(viable(aa,ss,j+1,m-1))cost+=visit(m-1,aa,ss,j+1,open);
            }
          }
        }
      }
    }
    if (!known && !root && cost>=threshold) {
      rows.push({a:key,s:String(s),m,i,ds:ds.slice(),cost});
      parts.push(cost);
      return 1;
    }
    return cost;
  }
  if (known)for (const r of known.values())parts.push(visit(r.m,BigInt(r.a),BigInt(r.s),r.i,r.ds,true));
  for(let e=3,a=27n;a<LIMIT;e++,a*=3n)parts.push(visit(9,a,(3n*a-1n)/2n,3,GOALS,true));
  return {rows,parts,stats};
}

function genPacket(rows){
 rows=rows.toSorted((u,v)=>Number(u.a)-Number(v.a));const n=rows.length, w=Math.max(1,Math.ceil(Math.log2(n+1)));let div=Math.max(1,n);for(;div<100000;div++)if(new Set(rows.map(r=>Number(r.a)%div)).size===n)break;
 let index=0n,data=0n;for(const [i,r] of rows.entries()){index|=BigInt(i+1)<<BigInt(w*(Number(r.a)%div));const mask=r.ds.reduce((v,d)=>v|(1n<<BigInt(d)),0n);
 if(BigInt(r.a)>>32n||BigInt(r.s)>>32n||r.i>=256||r.m>=16)throw Error('invalid packed fields');
 let q=BigInt(r.a)|(BigInt(r.s)<<32n)|(BigInt(r.i)<<64n)|(BigInt(r.m)<<72n)|(mask<<76n);data|=q<<BigInt(140*i);}
 for(const [j,r] of rows.entries()){
   const id=(index>>BigInt(w*(Number(r.a)%div))) & ((1n<<BigInt(w))-1n);
   const z=data>>BigInt(140*j);
   const ds=[2,6,14,18,22,26,34,38,42,46,54,58,62].filter(d=>((z>>BigInt(76+d))&1n)===1n);
   if(id!==BigInt(j+1)||(z&0xffffffffn)!==BigInt(r.a)||((z>>32n)&0xffffffffn)!==BigInt(r.s)||
      Number((z>>64n)&255n)!==r.i||Number((z>>72n)&15n)!==r.m||String(ds)!==String(r.ds))
     throw new Error('Numerical shard-table encoding did not round trip');
 }
 return `import W9061584.Shard
namespace W9061584.Search.Cuts
open W9061584.Search
structure Job where
  remaining : ℕ
  a : ℕ
  s : ℕ
  i : ℕ
  ds : List ℕ
deriving DecidableEq

/-- Every jump is authenticated against the complete state after constant-time lookup. -/
def count : ℕ := ${n}
def jump (a : ℕ) : ℕ :=\n  if ${rows.length ? rows.at(-1).a : 0} < a then 0 else\n  (0x${index.toString(16)} >>> (${w} * (a % ${div}))) % ${2**w}
def row (j : ℕ) : Job :=
  let z := 0x${data.toString(16)} >>> (140*j)
  ⟨(z >>> 72)%16, z%4294967296, (z >>> 32)%4294967296,
    (z >>> 64)%256, goals.filter fun d => (z >>> 76).testBit d⟩

def marked (m a s i : ℕ) (ds : List ℕ) : Bool :=
  let j := jump a
  if 0<j ∧ j≤count then decide (row (j-1) = ⟨m,a,s,i,ds⟩) else false

def stage (j : ℕ) : Bool :=
  let r := row j
  sharded marked r.remaining r.a r.s r.i r.ds

theorem marked_ok_of_certificates (allStages : ∀ j, j<count → stage j=true)
    (m a s i : ℕ) (ds : List ℕ) (h : marked m a s i ds=true) :
    sharded marked m a s i ds=true := by
  by_cases hj : 0<jump a ∧ jump a≤count
  · have he : row (jump a-1) = ⟨m,a,s,i,ds⟩ := by
      simpa [marked,hj] using h
    have hst := allStages (jump a-1) (by omega)
    unfold stage at hst
    rw [he] at hst
    exact hst
  · simp [marked,hj] at h

end W9061584.Search.Cuts
`;}
function makeNumerics(rows){const n=rows.length;const open='import W9061584.ShardData\n\nnamespace W9061584.Search.Cuts\n\n';let out=open+`set_option maxRecDepth 65536\nset_option maxHeartbeats 40000000\n\n`;
for(let j=0;j<n;j++)out+=`private theorem stage${j} : stage ${j} = true := by decide +kernel\n`;
out+='\nprivate theorem allStages : ∀ j, j<count → stage j=true\n';for(let j=0;j<n;j++)out+=`  | ${j}, _ => stage${j}\n`;out+=`  | j+${n}, h => by change j+${n} < ${n} at h; omega\n\n`;
out+=`private theorem cut_eq (m a s i : ℕ) (ds : List ℕ) :\n    sharded marked m a s i ds = verify m a s i ds :=\n  sharded_eq marked (marked_ok_of_certificates allStages) m a s i ds\n\ndef rootStage (e : ℕ) : Bool :=\n  let a := 3^e\n  sharded marked 9 a ((3*a-1)/2) 3 goals\n\n`;
for(let e=3;e<=44;e++)out+=`private theorem root${e} : rootStage ${e} = true := by decide +kernel\n`;
out+=`\ntheorem exhaustion {e : ℕ} (he : 3 ≤ e) (hu : e ≤ 44) : checkExponent e = true := by\n  have hroot : rootStage e = true := by\n    interval_cases e\n`;
for(let e=3;e<=44;e++)out+=`    · exact root${e}\n`;out+=`  simpa only [rootStage, checkExponent, cut_eq] using hroot\n\nend W9061584.Search.Cuts\n`;return out;}
const args=process.argv.slice(2);
const threshold=args[1]===undefined ? 400 : Number(args[1]);
if(!Number.isInteger(threshold) || threshold<2)throw new Error('Expected a threshold of at least two nodes');
const q=collect(threshold);
const byPrefix=new Map(q.rows.map(row=>[row.a,row]));
if(byPrefix.size!==q.rows.length)throw new Error('Duplicate prefix');
const replay=collect(threshold,byPrefix);
if(q.stats.nodes!==replay.stats.nodes || q.stats.tailChecks!==replay.stats.tailChecks ||
   q.stats.smallPrimeVisits!==replay.stats.smallPrimeVisits || replay.stats.hit!==q.rows.length)
  throw new Error('Composed replay disagrees with original tree');
const packet=genPacket(q.rows);
if(args[0] && args[0]!=='--self-test') {
  const {mkdir,writeFile}=await import('node:fs/promises');
  const {join}=await import('node:path');
  const dir=args[0];
  await mkdir(dir,{recursive:true});
  await writeFile(join(dir,'ShardData.lean'),packet);
  await writeFile(join(dir,'ShardNumerics.lean'),makeNumerics(q.rows));
}
console.log(JSON.stringify({threshold,marked:q.rows.length,rootCount:42,
  proofCount:replay.parts.length,maxNodesPerProof:Math.max(...replay.parts),
  full:q.stats,composed:replay.stats},null,2));
