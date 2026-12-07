// Exact finite arithmetic for the diagonal rational 2-torsion obstruction.
// Usage: node diagonal-sieve.mjs > diagonal-sieve.json
// All modular products below are < 28*30,000^3 < Number.MAX_SAFE_INTEGER.
// Arbitrarily large coefficient moduli and the final bounds use BigInt.
const D = 299856261311n;
const bound = 30_000;
const maxFactor = 199;
const initial = 4_324_320;
const initialPrimes = [31,41,89,179,1583,349,673,47,5039,593,4751,1847,3359,3167];
const gx = 285979449n, gy = 4773017430913n;
const mod = (a,p) => (a % p + p) % p;
const composite = new Uint8Array(bound + 1);
for (let p=2; p*p<=bound; p++) {
  if (!composite[p]) for (let j=p*p; j<=bound; j+=p) composite[j]=1;
}
function factors(n) {
  const out = [];
  for (let p=2; p*p<=n; p++) {
    if (n%p) continue;
    out.push(p);
    while (n%p===0) n/=p;
  }
  if (n>1) out.push(n);
  return out;
}
const saturation = new Map();
const rows = [];
for (let p=5; p<=bound; p++) {
  if (composite[p] || D%BigInt(p)===0n) continue;
  const inv = new Int32Array(p);
  inv[1]=1;
  for (let n=2; n<p; n++) inv[n]=p-(Math.floor(p/n)*inv[p%n])%p;
  const dd=Number(D%BigInt(p));
  const b=mod(-27*dd*dd*inv[4],p);
  const root=new Int32Array(p).fill(-1);
  for (let y=0; y<p; y++) root[y*y%p]=y;
  const rhs=x=>mod((x*x%p)*x+b,p);
  let order=p+1;
  // For p = 2 mod 3 cubing permutes the field, so the character sum is zero.
  if (p%3===1) {
    for (let x=0; x<p; x++) {
      const t=rhs(x);
      if (t) order+=root[t]<0 ? -1 : 1;
    }
  }
  // Store a finite point as x*p+y and the identity as -1.
  function add(P,Q) {
    if (P<0) return Q;
    if (Q<0) return P;
    const x=Math.floor(P/p), y=P%p, u=Math.floor(Q/p), v=Q%p;
    if (x===u && mod(y+v,p)===0) return -1;
    const slope=x===u ? mod(3*x*x*inv[mod(2*y,p)],p)
                      : mod((v-y)*inv[mod(u-x,p)],p);
    const z=mod(slope*slope-x-u,p);
    return z*p+mod(slope*(x-z)-y,p);
  }
  function mul(n,P) {
    let ans=-1;
    while (n) {
      if (n%2) ans=add(ans,P);
      P=add(P,P);
      n=Math.floor(n/2);
    }
    return ans;
  }
  const G=Number(gx%BigInt(p))*p+mod((2*Number(gy%BigInt(p))+1)*inv[2],p);
  if ((G%p)**2%p!==rhs(Math.floor(G/p)) || mul(order,G)!==-1)
    throw Error('bad point or group order at '+p);
  const divisors=factors(order);
  for (const l of divisors) {
    if (!saturation.has(l) && mul(order/l,G)!==-1)
      saturation.set(l,{prime:l,p,order});
  }
  if (divisors.some(l=>l>maxFactor)) continue;
  let po=order;
  for (const l of divisors) {
    while (po%l===0 && mul(po/l,G)===-1) po/=l;
  }
  // w^3+(1-3w)q-Dq^2=0; enumerate all admissible affine q via its quadratic.
  const qs=new Uint8Array(p), denom=inv[mod(2*dd,p)];
  for (let w=0; w<p; w++) {
    const s=mod(3*w-1,p);
    const r=root[mod(s*s+4*dd*(w*w%p)*w,p)];
    if (r<0) continue;
    qs[mod((-s+r)*denom,p)]=1;
    qs[mod((-s-r)*denom,p)]=1;
  }
  const good=new Uint8Array(po), ic=inv[mod(27*dd*dd,p)];
  let P=-1;
  for (let n=0; n<po; n++) {
    if (P<0) good[n]=1; // points reducing to infinity cannot be discarded here
    else {
      const x=Math.floor(P/p);
      good[n]=qs[mod((x*x%p)*x%p*ic,p)];
    }
    P=add(P,G);
  }
  if (P!==-1 || !good[0]) throw Error('order or identity at '+p);
  rows.push({p,order,po,good});
}
// Every candidate reduces to O at good 2, so its true global coefficient is 0 mod 3.
let alive=Array.from({length:initial/3},(_,i)=>3*i);
const base=[];
for (const p of initialPrimes) {
  const r=rows.find(row=>row.p===p);
  if (!r || initial%r.order) throw Error('invalid base group order');
  alive=alive.filter(n=>r.good[n%r.po]);
  base.push([p,r.order,r.po,alive.length]);
}
if (alive.length!==1 || alive[0]!==0) throw Error('base sieve');
let M=BigInt(initial);
const rounds=[];
const ell=Array.from({length:maxFactor-1},(_,i)=>i+2)
               .filter(p=>!composite[p] && saturation.has(p));
for (;;) {
  const lifted=[];
  for (const l of ell) {
    const L=M*BigInt(l), ok=Array(l).fill(true), steps=[];
    let count=l;
    for (const r of rows) {
      if (L%BigInt(r.order)!==0n || M%BigInt(r.po)===0n) continue;
      const k=Number(M%BigInt(r.po)), prev=count;
      for (let j=1; j<l; j++) {
        if (ok[j] && !r.good[j*k%r.po]) { ok[j]=false; count--; }
      }
      if (count<prev) steps.push([r.p,r.order,r.po,count]);
      if (count===1) break;
    }
    if (count===1) lifted.push({l,steps});
  }
  if (!lifted.length) break;
  for (const {l} of lifted) M*=BigInt(l);
  rounds.push(lifted);
}
const used=ell.filter(l=>M%BigInt(l)===0n);
const witnesses=used.map(l=>saturation.get(l));
if (factors(initial).some(l=>!used.includes(l))) throw Error('missing index certificate');
const forced=rows.filter(r=>M%BigInt(r.order)===0n).map(r=>r.p);
let lower=8n*D;
for (const p of forced) lower*=BigInt(p)**3n;
const J=10n**18n+1n, gcdBound=3n**6n*D**2n, upper=1n+54n*D**2n;
// log2(3D) + log2(upper)/3 < 70; our simple counting bound uses 10^9.
if (gcdBound*8n>=10n**27n || 27n*D**3n*upper>=2n**210n)
  throw Error('height constants');
const power=M*M/(J*J)-70n;
if (power<=10n**127n || forced.length!==1773) throw Error('summary changed');
const data={bound,maxFactor,initial,base,rounds,saturation:witnesses,modulus:String(M),
 forcedCount:forced.length,forcedPrimes:forced,
 decimalDigitsOfMaxRatioBound:String(lower/2n).length,
 binaryExponentLowerBound:String(power)};
console.log(JSON.stringify(data,null,2));
