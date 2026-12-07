/** Recompute a full-plane coverage bound for the fixed Erdős 203 progression. */
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const file = name => JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
const certificate = file("stripe-720-whole-plane.json");
const baseline = file("stripe-720-first-fresh.json");
const oldModulus = BigInt(baseline.modulus);
const oldPeriod = BigInt(file("stripe-720-power-grids.json").period);
const primary = [2,3,5,7,11,13,17,19,23,29,31,37,59];
const scale = 2**28;
const weightScale = 2**32;

function gcd(a,b) {
  while (b) [a,b] = [b,a%b];
  return a;
}
function pow(a,n,p) {
  let value = 1;
  while (n) {
    if (n%2) value = value*a%p;
    a = a*a%p;
    n = Math.floor(n/2);
  }
  return value;
}
function sieve(bound) {
  const least = new Uint32Array(bound+1);
  for (let p=2; p<=bound; p++) {
    if (least[p]) continue;
    least[p] = p;
    for (let k=p*p; k<=bound; k+=p) if (!least[k]) least[k]=p;
  }
  return least;
}
function primeLog(a,b,q,p) {
  if (a===1) {
    assert.notEqual(b,1);
    return -1;
  }
  const width = Math.ceil(Math.sqrt(q));
  const baby = new Map();
  let u=1;
  for (let i=0; i<width; i++) {
    if (!baby.has(u)) baby.set(u,i);
    u=u*a%p;
  }
  const jump=pow(u,p-2,p);
  u=b;
  for (let j=0; j<=width; j++) {
    const v=baby.get(u);
    if (v!==undefined) {
      const d=(j*width+v)%q;
      assert.equal(pow(a,d,p),b);
      return d;
    }
    u=u*jump%p;
  }
  throw Error("prime-order logarithm missing");
}
function lowCharacter(p,q) {
  const a=pow(2,q,p), b=pow(3,q,p);
  let h=1440;
  for (const r of [2,3,5]) {
    while (h%r===0 && pow(a,h/r,p)===1 && pow(b,h/r,p)===1) h/=r;
  }
  if (h===1) return [1,0,0,0];
  const factors=[2,3,5].filter(r=>h%r===0);
  let g=b;
  for (let i=0; i<h && factors.some(r=>pow(g,h/r,p)===1); i++) g=g*a%p;
  let A=-1, B=-1, t=1;
  for (let j=0; j<h; j++) {
    if (t===a) A=j;
    if (t===b) B=j;
    t=t*g%p;
  }
  assert(A>=0 && B>=0 && t===1);
  return [h,A,B,267*A%h];
}
function pencils(least) {
  const rows=[], used=new Set();
  for (let p=5; p<least.length; p+=2) {
    if (least[p]!==p) continue;
    const a=pow(2,288,p), b=pow(3,720,p);
    let n=p-1, q=n;
    while (n>1) {
      const r=least[n];
      while (n%r===0) n/=r;
      while (q%r===0 && pow(a,q/r,p)===1 && pow(b,q/r,p)===1) q/=r;
    }
    if (q<2 || least[q]!==q || oldPeriod%BigInt(q)===0n) continue;
    if (oldModulus%BigInt(p)===0n) continue;
    const d=primeLog(a,b,q,p);
    const key=q+","+d;
    if (used.has(key)) continue;
    used.add(key);
    rows.push([q,p,d,...lowCharacter(p,q)]);
  }
  return rows;
}
function checkOrdinary(rows,least,expanded=false) {
  const selected=new Set();
  for (const [p,n,a,b,c,g] of rows) {
    assert(p>3 && !selected.has(p));
    if (p<least.length) assert.equal(least[p],p);
    else {
      assert(Number.isSafeInteger((p-1)*(p-1)));
      for (let d=2; d*d<=p; d++) if (least[d]===d) assert.notEqual(p%d,0);
    }
    selected.add(p);
    assert(n>0 && a<n && b<n && c<n);
    if (expanded) {
      let rest=n;
      for (const q of primary) while (rest%q===0) rest/=q;
      assert.equal(rest,1);
    } else assert.equal(oldPeriod%BigInt(n),0n);
    assert.equal(pow(g,n,p),1);
    assert.equal(pow(g,a,p),2);
    assert.equal(pow(g,b,p),3);
    for (const r of primary) if (n%r===0) assert.notEqual(pow(g,n/r,p),1);
  }
}
function inverse(a,n) {
  if (n===1) return 0;
  for (let v=1; v<n; v++) if (a*v%n===1) return v;
  throw Error("nonunit linear coefficient");
}
// Visit exactly the pairs satisfying a*x+b*y=c modulo a divisor of T.
function linePairs(T,h,a,b,c,visit) {
  const s=gcd(b%h,h), m=h/s, inv=inverse((b%h)/s,m);
  for (let x=0; x<T; x++) {
    const v=((c-a*x)%h+h)%h;
    if (v%s) continue;
    for (let y=v/s*inv%m; y<T; y+=m) visit(x,y,x*T+y);
  }
}
function pop32(v) {
  v-=(v>>>1)&0x55555555;
  v=(v&0x33333333)+((v>>>2)&0x33333333);
  return (((v+(v>>>4))&0x0f0f0f0f)*0x01010101)>>>24;
}
function ceilProduct(x,n,d) {
  const total=x*n+d-1;
  assert(Number.isSafeInteger(total));
  return Math.floor(total/d);
}
function conditionalExterior(least, canonical, z) {
  const oldDirections=new Set(canonical.map(r=>r[0]+","+r[2]));
  const candidates=new Map();
  for (let p=5; p<=z.conditional_prime_bound; p+=2) {
    if (least[p]!==p || oldModulus%BigInt(p)===0n) continue;
    const a=pow(2,288,p), b=pow(3,720,p);
    let n=p-1, order=n;
    while (n>1) {
      const r=least[n];
      while (n%r===0) n/=r;
      while (order%r===0 && pow(a,order/r,p)===1 && pow(b,order/r,p)===1) order/=r;
    }
    const h=gcd(order,30),q=order/h;
    if (h<=1 || q<2 || least[q]!==q || oldPeriod%BigInt(q)===0n) continue;
    if (pow(a,15*q,p)!==1 || pow(b,6*q,p)!==1) continue;
    const d=primeLog(pow(a,h,p),pow(b,h,p),q,p);
    if (oldDirections.has(q+","+d)) continue;
    if (!candidates.has(q)) candidates.set(q,[]);
    candidates.get(q).push([p,d]);
  }
  assert.equal(createHash("sha256").update(z.phase_choices).digest("hex"),z.phase_choices_sha256);
  let bit=0;
  const result=[];
  for (const q of [...candidates.keys()].sort((a,b)=>a-b)) {
    for (const [p,d] of candidates.get(q)) {
      const anchor=z.phase_choices.charCodeAt(bit++)-65;
      assert(anchor>=0 && anchor<z.old_cells.length);
      const [k,l]=z.old_cells[anchor], a=pow(2,q,p), b=pow(3,q,p);
      let h=4320;
      assert.equal(pow(a,h,p),1);
      assert.equal(pow(b,h,p),1);
      for (const r of [2,3,5]) {
        while (h%r===0 && pow(a,h/r,p)===1 && pow(b,h/r,p)===1) h/=r;
      }
      const primeFactors=[2,3,5].filter(r=>h%r===0);
      let g=b;
      for (let i=0; i<h && primeFactors.some(r=>pow(g,h/r,p)===1); i++) g=g*a%p;
      let A=-1,B=-1,w=1;
      for (let i=0; i<h; i++) {
        if (w===a) A=i;
        if (w===b) B=i;
        w=w*g%p;
      }
      assert(A>=0 && B>=0 && w===1);
      result.push([q,p,d,h,A,B,(A*k+B*l)%h]);
    }
  }
  assert.equal(bit,z.conditional_factors);
  return result;
}
function selectExtra(rows,T) {
  const selected=new Map();
  for (const r of rows) {
    const key=r[0]+","+r[2];
    if (T%r[3]===0 && (!selected.has(key) || r[3]<selected.get(key)[3])) selected.set(key,r);
  }
  return [...selected.values()];
}
function exactOrdinaryGroups(T,live,ordinary) {
  const groups=new Map(), cells=T*T;
  let count=0;
  for(const [p,n,a,b,c] of ordinary) {
    const g=gcd(n,T),q=n/g;
    if(!primary.includes(q))continue;
    const A=a*(T/g)%q,B=b*(T/g)%q,f=inverse(B||A,q),d=B?A*f%q:-1;
    if(!groups.has(q))groups.set(q,[]);
    groups.get(q).push([g,a,b,c,f,d]);
    count++;
  }
  for(const [q,rows] of groups) {
    const estimated=rows.reduce((s,r)=>s+cells/r[0],0);
    assert(Number.isSafeInteger(estimated));
    const head=new Int32Array(cells),next=new Int32Array(estimated+1),code=new Uint16Array(estimated+1);
    let pos=0;
    for(const [g,a,b,c,f,d] of rows) linePairs(T,g,a,b,c,(x,y,i)=>{
      if(!live[i])return;
      const raw=(c-a*x-b*y)/g,phase=((raw%q+q)%q)*f%q;
      pos++; next[pos]=head[i]; head[i]=pos; code[pos]=(d+1)*q+phase;
    });
    const inv=Array.from({length:q},(_,i)=>i?inverse(i,q):0);
    const pairs=new Uint16Array(q*q),touched=[];
    const phaseCode=[],d=[],f=[],seen=new Uint8Array(q*(q+1));
    for(let i=0;i<cells;i++) {
      if(!head[i])continue;
      for(let j=head[i];j;j=next[j]) {
        const z=code[j];
        if(seen[z])continue;
        seen[z]=1;phaseCode.push(z);d.push(Math.floor(z/q)-1);f.push(z%q);
      }
      const s=d.length;
      let hits=s*q;
      for(let a=0;a<s;a++)for(let b=0;b<a;b++) {
        if(d[a]===d[b])continue;
        let x,y;
        if(d[a]<0) {x=f[a];y=(f[b]-d[b]*x)%q;}
        else if(d[b]<0) {x=f[b];y=(f[a]-d[a]*x)%q;}
        else {
          x=(f[a]-f[b])*inv[(d[a]-d[b]+q)%q]%q;
          if(x<0)x+=q;
          y=(f[a]-d[a]*x)%q;
        }
        if(y<0)y+=q;
        const k=x*q+y;
        if(pairs[k]===0)touched.push(k);
        pairs[k]++;
      }
      for(const k of touched) {
        const n=(1+Math.sqrt(1+8*pairs[k]))/2;
        assert(Number.isInteger(n));
        hits-=n-1;pairs[k]=0;
      }
      assert(hits>=0&&hits<=q*q);
      live[i]=ceilProduct(live[i],q*q-hits,q*q);
      for(const z of phaseCode)seen[z]=0;
      phaseCode.length=d.length=f.length=touched.length=0;
    }
  }
  return count;
}

// The two largest distinct directions are independent. The second bound
// subtracts every line and adds intersections of every nonparallel pair.
function ordinaryGroups(T,live,ordinary) {
  const groups=new Map();
  let count=0;
  for (const [p,n,a,b,c] of ordinary) {
    const g=gcd(n,T), q=n/g;
    if (!primary.includes(q)) continue;
    const A=a*(T/g)%q, B=b*(T/g)%q, inv=inverse(B||A,q);
    const dir=B ? A*inv%q : -1;
    if (!groups.has(q)) groups.set(q,new Map());
    const byDir=groups.get(q);
    if (!byDir.has(dir)) byDir.set(dir,[]);
    byDir.get(dir).push([g,a,b,c,inv]);
    count++;
  }
  const n=T*T;
  for (const [q,byDir] of groups) {
    const max1=new Uint8Array(n), max2=new Uint8Array(n);
    const sum=new Uint16Array(n), squares=new Uint32Array(n);
    for (const rows of byDir.values()) {
      const low=new Uint32Array(n), high=new Uint32Array(n);
      for (const [g,a,b,c,inv] of rows) {
        linePairs(T,g,a,b,c,(x,y,i)=>{
          const u=(c-a*x-b*y)/g;
          assert(Number.isSafeInteger(u));
          const phase=((u%q+q)%q)*inv%q;
          if (phase<32) low[i]|=1<<phase;
          else high[i]|=1<<(phase-32);
        });
      }
      for (let i=0; i<n; i++) {
        const v=pop32(low[i])+pop32(high[i]);
        sum[i]+=v;
        squares[i]+=v*v;
        if (v>max1[i]) {
          max2[i]=max1[i];
          max1[i]=v;
        } else if (v>max2[i]) max2[i]=v;
      }
    }
    for (let i=0; i<n; i++) {
      const paired=(q-max1[i])*(q-max2[i]);
      const pairs=(sum[i]*sum[i]-squares[i])/2;
      const bonferroni=q*q-sum[i]*q+pairs;
      assert(Number.isInteger(pairs) && bonferroni>=0);
      live[i]=ceilProduct(live[i],Math.min(paired,bonferroni),q*q);
    }
  }
  return count;
}
function analyze(T,all,ordinary,exact) {
  const coarse=ordinary.filter(r=>T%r[1]===0);
  const n=T*T, live=new Float64Array(n);
  let opening=0;
  for (let x=0; x<T; x++) for (let y=0; y<T; y++) {
    if (coarse.some(([,h,a,b,c])=>(a*x+b*y-c)%h===0)) continue;
    live[x*T+y]=scale;
    opening++;
  }
  const small=new Map(), large=new Map();
  let smallCount=0, largeCount=0;
  for (const [q,p,dir,h,a,b,c] of all) {
    if (T%h) continue;
    if (q<=certificate.small_degree_limit) {
      if (!small.has(q)) small.set(q,[]);
      small.get(q).push([h,a,b,c]);
      smallCount++;
    } else {
      const key=[h,a,b,c].join(",");
      large.set(key,(large.get(key)||0)+Math.floor(weightScale/(q+1)));
      largeCount++;
    }
  }
  for (const [q,rows] of small) {
    const active=new Uint16Array(n);
    for (const [h,a,b,c] of rows) linePairs(T,h,a,b,c,(x,y,i)=>active[i]++);
    for (let i=0; i<n; i++) {
      if (!live[i] || !active[i]) continue;
      assert(active[i]<=q+1);
      live[i]=ceilProduct(live[i],q*q-1-active[i]*(q-1),q*q);
    }
  }
  const ordinaryCount=exact ? exactOrdinaryGroups(T,live,ordinary) : ordinaryGroups(T,live,ordinary);
  const intermediate=live.reduce((a,b)=>a+b,0);
  assert(Number.isSafeInteger(intermediate));
  const masses=new Float64Array(n);
  for (const [key,w] of large) {
    const [h,a,b,c]=key.split(",").map(Number);
    linePairs(T,h,a,b,c,(x,y,i)=>{masses[i]+=w;});
  }
  const W=BigInt(weightScale), v=6n*W**3n;
  let total=0n;
  for (let i=0; i<n; i++) {
    if (!live[i]) continue;
    assert(Number.isSafeInteger(masses[i]));
    const s=BigInt(masses[i]);
    const den=v+6n*s*W**2n+3n*s*s*W+s**3n;
    total+=(BigInt(live[i])*v+den-1n)/den;
  }
  const denom=BigInt(n*scale), div=gcd(total,denom);
  return {
    T,base:coarse.length,opening,scale,small_pencil_groups:small.size,
    small_pencils:smallCount,ordinary_one_coordinate:ordinaryCount,
    large_pencils:largeCount,large_phase_groups:large.size,
    intermediate_missed_numerator:intermediate,large_weight_scale:weightScale,
    missed_upper:`${total/div}/${denom/div}`,
    covered_lower:`${(denom-total)/div}/${denom/div}`
  };
}
const least=sieve(certificate.exterior_prime_bound);
checkOrdinary(certificate.ordinary_rows,least);
const outside=pencils(least);
assert.equal(outside.length,certificate.pencil_rows);
const digest=createHash("sha256");
for (const row of outside) digest.update(row.join(" ")+"\n");
assert.equal(digest.digest("hex"),certificate.pencil_rows_sha256);
const conditional=conditionalExterior(least,outside,file("stripe-720-conditional-pencils.json"));
assert.equal(conditional.length,11055);
export { certificate, outside, conditional, selectExtra, checkOrdinary, linePairs, inverse, ceilProduct, primary, scale, weightScale, least, oldPeriod, pow, primeLog };
if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
  const arg=process.argv.slice(2).find(v=>v!=="--baseline");
  const gate=arg===undefined ? null : Number(arg);
  const baseGate=process.argv.includes("--baseline");
  const receipts=baseGate ? certificate.covered : certificate.conditioned;
  if (gate!==null) assert(receipts.some(r=>r.T===gate));
  for (const fact of receipts) {
    if (gate!==null && fact.T!==gate) continue;
    const selections=baseGate ? outside : outside.concat(selectExtra(conditional,fact.T));
    const result=analyze(fact.T,selections,certificate.ordinary_rows,!baseGate);
    assert.deepEqual(result,fact);
    console.log("T =",fact.T,"full-plane lower bound",fact.covered_lower);
  }
}
