// Verify all odd q in [-999,999] for each of the two common divisors.
import { readFileSync } from 'node:fs';
const data = JSON.parse(readFileSync(new URL('./input.json',import.meta.url),'utf8'));
const N=210768n;
const cutoff=100000000n;
const known=new Set();
function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
function modPow(a,k,n) {
  let r=1n;
  while(k) { if(k&1n) r=r*a%n; a=a*a%n; k>>=1n; }
  return r;
}
function verifyPrime(p) {
  if(known.has(p)) return;
  if(p<2n) throw Error('prime less than 2');
  if(p<=cutoff) {
    if(p%2n===0n&&p!==2n) throw Error('composite small prime');
    for(let d=3n;d*d<=p;d+=2n) if(p%d===0n) throw Error('composite small prime');
  } else {
    const c=data.lucas[String(p)];
    if(!c) throw Error('missing Lucas certificate');
    const factors=c.f.map(BigInt);
    if(factors.reduce((a,b)=>a*b,1n)!==p-1n) throw Error('incorrect order factorization');
    const witnesses=new Map(c.w.map(([q,a])=>[BigInt(q),BigInt(a)]));
    for(const q of new Set(factors)) {
      verifyPrime(q);
      const a=witnesses.get(q);
      if(a===undefined || modPow(a,p-1n,p)!==1n ||
        gcd((modPow(a,(p-1n)/q,p)+p-1n)%p,p)!==1n) throw Error('invalid Lucas certificate');
    }
  }
  known.add(p);
}
function localTable(g,m) {
  const q2=Number(g*g%BigInt(m)),k=Number(N/g%BigInt(m));
  const cb=Array.from({length:m},(_,i)=>(i*i%m)*i%m), table=new Uint8Array(m);
  const step=(m%2===0)?2:1, first=step-1;
  for(let q=0;q<m;q++) {
    const L=((q2*q-k)%m+m)%m;
    for(let x=first;x<m&&!table[q];x+=step) for(let y=first;y<m;y+=step) {
      const z=(L-x-y+2*m)%m;
      if(step===2 && z%2===0) continue;
      if((cb[x]+cb[y]+cb[z])%m===q) {table[q]=1;break;}
    }
  }
  return table;
}
function sqrt(n) {
  if(n<2n) return n;
  let t=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;) {const u=(t+n/t)/2n;if(u>=t)return t;t=u;}
}
function factorSearch(n,g,q,factors) {
  const L=g*g*q-n/g, numerator=L**3n-q;
  if(numerator%24n!==0n) throw Error('nonintegral reduced product');
  const C=numerator/24n,A=C<0n?-C:C;
  if(A===0n) throw Error('zero product requires separate treatment');
  if(factors.reduce((a,b)=>a*b,1n)!==A) throw Error('wrong factorization');
  const powers=new Map();
  for(const p of factors){verifyPrime(p);powers.set(p,(powers.get(p)||0)+1);}
  let divisors=[1n];
  for(const [p,e] of powers){
    const old=divisors.slice(); let mult=1n;
    for(let i=1;i<=e;i++){mult*=p;for(const d of old){const t=d*mult;if(t**3n<=A)divisors.push(t);}}
  }
  let tests=0;const hits=new Set();
  for(const d of divisors)for(const U of [d,-d]){
    tests++;const B=L-U,D=B*B-4n*(C/U);
    if(D<0n)continue;
    const r=sqrt(D);if(r*r!==D||(B+r)%2n!==0n)continue;
    const V=(B+r)/2n,W=B-V,Z=[U,V,W].map(t=>g*(L-2n*t)).sort((a,b)=>a<b?-1:a>b?1:0);
    if(Z.some(x=>x%2n===0n)||Z.reduce((s,x)=>s+x**3n-x,0n)!==n)throw Error('back-substitution');
    hits.add(Z.map(String).join(','));
  }
  return {tests,hits:[...hits]};
}
verifyPrime(4391n);
if(16n*3n*4391n!==N)throw Error('factorization of the target');
const controls=[];
for(const [Z,factors] of [[[1n,3n,5n],[2n,2n,2n,3n]],[[-7n,3n,5n],[2n,2n,2n]]]){
  const g=4391n,q=Z.reduce((s,v)=>s+v**3n,0n),coords=Z.map(v=>g*v),n=coords.reduce((s,v)=>s+v**3n-v,0n);
  const out=factorSearch(n,g,q,factors);
  if(!out.hits.includes(coords.join(',')))throw Error('positive-control failure');
  controls.push({N:String(n),q:Number(q),...out});
}
const runs=[];
for(const g of [4391n,13173n]) {
  const factors=new Map(data.factorizations[g].map(([q,fs])=>[q,fs.map(BigInt)]));
  const moduli=[32,9,5,7,128,27], tables=moduli.map(m=>localTable(g,m));
  const counts={},hits=[];let planes=0,tests=0,kept=0;
  for(let q=-999;q<=999;q+=2) {
    planes++;const idx=moduli.findIndex((m,i)=>!tables[i][(q%m+m)%m]);
    if(idx!==-1) {const m=moduli[idx];counts[m]=(counts[m]||0)+1;continue;}
    if(!factors.has(q))throw Error('missing survivor factorization');
    const r=factorSearch(N,g,BigInt(q),factors.get(q));kept++;tests+=r.tests;
    if(r.hits.length)hits.push({q,hits:r.hits});
  }
  if(kept!==factors.size||hits.length)throw Error('coverage or witness discrepancy');
  runs.push({g:Number(g),planes,localRejects:counts,fullyFactored:kept,signedDivisorTests:tests,hits,
    absTotalAtLeast:String(1001n*g**3n-N),absOddCoordinateAtLeast:String(1001n*g**3n-N+2n*g)});
}
console.log(JSON.stringify({controls,runs,distinctCertifiedPrimes:known.size},null,2));
