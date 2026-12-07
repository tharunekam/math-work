// Run with Node.js 18 or later. All polynomial and height arithmetic uses BigInt.
import { readFileSync } from 'node:fs';
const input = JSON.parse(readFileSync(new URL('./input.json', import.meta.url), 'utf8'));
const abs = x => x < 0n ? -x : x;
const mod = (x, m) => (x % m + m) % m;
const value = (f, x) => f.reduce((a, b) => a * x + b, 0n);
const hom = (f, s, t) => f.reduce((a, b, i) =>
  a + b * s ** BigInt(f.length - 1 - i) * t ** BigInt(i), 0n);
const product = xs => xs.reduce((a,b) => a*b, 1n);
const dot = (a,b) => a.reduce((v,x,i) => v + x*b[i],0n);
function gcd(a,b) {
  a = abs(a); b = abs(b);
  while (b) [a,b] = [b,a%b];
  return a;
}
function inverse(a,m) {
  let r=m, z=mod(a,m), t=0n, s=1n;
  while (z) {
    const q=r/z;
    [r,z,t,s]=[z,r-q*z,s,t-q*s];
  }
  if (r!==1n) throw Error('nonunit');
  return mod(t,m);
}
function power(a,n,m) {
  let out=1n;
  while (n) {
    if (n&1n) out=out*a%m;
    a=a*a%m;
    n>>=1n;
  }
  return out;
}
function determinant(matrix) {
  if (matrix.length===1) return matrix[0][0];
  return matrix[0].reduce((a,entry,i) => a + (i%2?-1n:1n)*entry*
    determinant(matrix.slice(1).map(row=>row.filter((_,j)=>i!==j))),0n);
}
function primeProof(n, proven) {
  if (n===2n || proven.has(n)) return;
  const record=input.primes[String(n)];
  if (!record) throw Error('missing primality certificate');
  const factors=record.f.map(BigInt);
  if (product(factors)!==n-1n) throw Error('incomplete factorization of p-1');
  const lookup=new Map(record.w.map(([q,w])=>[BigInt(q),BigInt(w)]));
  for (const q of new Set(factors)) {
    if (q>=n) throw Error('invalid prime recursion');
    primeProof(q,proven);
    const w=lookup.get(q);
    if (power(w,n-1n,n)!==1n || gcd(power(w,(n-1n)/q,n)-1n,n)!==1n)
      throw Error('failed Lucas criterion');
  }
  proven.add(n);
}
function tangent(point,u,v,shift) {
  const gradient=point.map(a=>3n*a*a-1n);
  const cross=[u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]];
  if (dot(gradient,u) || dot(gradient,v) || cross.reduce(gcd,0n)!==1n)
    throw Error('unsaturated tangent basis');
  let cubic=Array(4).fill(0n), quadratic=Array(3).fill(0n);
  for (let i=0;i<3;i++) {
    const a=u[i], b=v[i];
    [a**3n,3n*a*a*b,3n*a*b*b,b**3n].forEach((z,j)=>cubic[j]+=z);
    [a*a,2n*a*b,b*b].forEach((z,j)=>quadratic[j]-=3n*point[i]*z);
  }
  const content=[...cubic,...quadratic].reduce(gcd,0n);
  cubic=cubic.map(z=>z/content); quadratic=quadratic.map(z=>z/content);
  const matrix=Array.from({length:5},(_,i)=>Array.from({length:5},(_,j)=>
    i<2 ? cubic[j-i]??0n : quadratic[j-i+2]??0n));
  const [a,b,c,d]=cubic,[e,f,g]=quadratic,k=BigInt(shift);
  const F=[a-b*k+c*k*k-d*k**3n,b-2n*c*k+3n*d*k*k,c-3n*d*k,d];
  const G=[e-f*k+g*k*k,f-2n*g*k,g];
  return {point,u,v,shift:k,cubic,quadratic,F,G,resultant:abs(determinant(matrix))};
}
function certifyComplexRoots({F}, center, num, den, noRootPrime) {
  const [a,b,c,d]=F,t=BigInt(center),n=BigInt(num),m=BigInt(den);
  const translated=[a,3n*a*t+b,3n*a*t*t+2n*b*t+c,value(F,t)];
  const lead=abs(a)*n**3n;
  const rest=abs(translated[1])*n*n*m+abs(translated[2])*n*m*m+abs(translated[3])*m**3n;
  if (lead<=rest || a<=0n) throw Error('missing complex root radius');
  const disc=18n*a*b*c*d-4n*b**3n*d+b*b*c*c-4n*a*c**3n-27n*a*a*d*d;
  if (disc>=0n) throw Error('not exactly one real root');
  const lower=(-disc)*m**4n/(64n*a**3n*n**4n);
  if (lower<=2n) throw Error('insufficient global distance bound');
  const p=BigInt(noRootPrime);
  if (a%p===0n) throw Error('rational root not excluded at infinity');
  for (let x=0n;x<p;x++) if (value(F,x)%p===0n) throw Error('rational root not excluded');
  return String(lower);
}
function sieveTargets(model,factors) {
  const {cubic,quadratic,point,u,v}=model;
  let candidates=[1n,-1n];
  for (const [p,e] of factors)
    candidates=candidates.flatMap(x=>Array.from({length:e+1},(_,i)=>x*p**BigInt(i)));
  const initial=candidates.length, changes=[];
  const valuation=(x,p,max)=>{
    let i=0;
    while (i<=max && x%p===0n) { i++; x/=p; }
    return i;
  };
  for (let pn=2;pn<=199;pn++) {
    let prime=true;
    for (let q=2;q*q<=pn;q++) if(pn%q===0) {prime=false;break;}
    if (!prime) continue;
    const p=BigInt(pn), max=factors.get(p)??0, period=pn===3?9n:p, classes=[];
    const key=z=>pn===3 ? z : pn%3===1 ? power(z,(p-1n)/3n,p) : 1n;
    for (let e=0;e<=max;e++) {
      const hp=p**BigInt(e), bound=hp*period, ok=new Set();
      for (const rev of [false,true]) {
        const f=rev?[...cubic].reverse():cubic, g=rev?[...quadratic].reverse():quadratic;
        for (let x=0n;x<bound;x+=rev?p:1n) {
          const fv=value(f,x),gv=value(g,x);
          if (valuation(fv,p,max)!==e || gv%hp!==0n) continue;
          if (pn===2) {
            const s=rev?1n:x,t=rev?x:1n;
            if (gv/hp%2n===0n || point.some((a,i)=>(a+s*u[i]+t*v[i])%2n===0n)) continue;
          }
          const z=mod(fv/hp,period);
          ok.add(key(z));
          if (pn===3) ok.add(mod(-z,9n));
        }
      }
      classes.push(ok);
    }
    const before=candidates.length;
    candidates=candidates.filter(h=>{
      const e=valuation(h,p,max);
      return classes[e].has(key(mod(h/p**BigInt(e),period)));
    });
    if (before!==candidates.length) changes.push([pn,before,candidates.length]);
  }
  return {initial,changes,candidates};
}
function polyGcd(f,g,p) {
  const trim=h=>{
    let i=0;
    while(i<h.length && h[i]%p===0n)i++;
    return h.slice(i).map(z=>mod(z,p));
  };
  f=trim(f);g=trim(g);
  while(g.length) {
    while(f.length>=g.length){
      const c=mod(f[0]*inverse(g[0],p),p);
      f=trim(f.map((z,i)=>z-c*(g[i]??0n)));
    }
    [f,g]=[g,f];
  }
  return f;
}
function congruenceClasses({F,G}, factors, candidates) {
  const sets=new Map();
  for (const [p,exp] of factors) {
    if (F[0]%p===0n) throw Error('noninvertible homogeneous denominator');
    let last=[0n];
    for (let e=1;e<=exp;e++) {
      const q=p**BigInt(e),roots=[];
      if (q<=20000n) {
        for(const a of last) for(let i=0n;i<p;i++) {
          const x=a+i*(q/p);
          if(value(F,x)%q===0n && value(G,x)%q===0n) roots.push(x);
        }
      } else {
        if (e!==1) throw Error('unsupported high prime power');
        const g=polyGcd(F,G,p);
        if(g.length===2) roots.push(mod(-g[1]*inverse(g[0],p),p));
        else if(g.length!==1) throw Error('unexpected projective root degree');
      }
      for(const x of roots) if(value(F,x)%q || value(G,x)%q) throw Error('wrong root');
      sets.set(q,roots);last=roots;
    }
  }
  const jobs=[];
  for(const h of candidates){
    const H=abs(h);let r=[0n],m=1n;
    for(const [p,exp] of factors){
      let e=0;
      while(e<exp && H%p**BigInt(e+1)===0n)e++;
      if(!e)continue;
      const q=p**BigInt(e),next=[];
      for(const a of r)for(const b of sets.get(q))next.push(a+m*mod((b-a)*inverse(m,q),q));
      r=next;m*=q;
    }
    if(m!==H)throw Error('missing CRT factor');
    for(const a of r)jobs.push([h,a]);
  }
  return jobs;
}
function convergents(model,jobs,bound,target) {
  const {point,u,v,shift,F,G}=model;
  let steps=0,hits=0,integral=0,maxQ=0n;
  const witnesses=new Set();
  for(const [h,r] of jobs) {
    const m=abs(h),[a,b,c]=F;
    let f=[a*m**3n,(3n*a*r+b)*m*m,(3n*a*r*r+2n*b*r+c)*m,value(F,r)];
    let lo=-100n,hi=100n;
    if(value(f,lo)>=0n || value(f,hi)<=0n) throw Error('root bracket');
    while(lo+1n<hi){
      const x=(lo+hi)>>1n;
      if(value(f,x)<0n)lo=x;else hi=x;
    }
    let q=lo,p0=0n,p1=1n,t0=1n,t1=0n;
    for(;;){
      const k=q*p1+p0,t=q*t1+t0;
      if(t>bound)break;
      const s=m*k+r*t,fval=value(f,q);
      if(fval===h){
        if(hom(F,s,t)!==fval)throw Error('homography');
        hits++;
        const g=hom(G,s,t);
        if(g%h===0n){
          const oldT=t-shift*s, lambda=g/h;
          const sol=point.map((x,i)=>x+lambda*(s*u[i]+oldT*v[i]));
          if(sol.reduce((z,x)=>z+x**3n-x,0n)!==target)throw Error('tangent identity');
          integral++;
          if(sol.every(x=>x%2n!==0n))witnesses.add(sol.map(String).join(','));
        }
      }
      if(t>maxQ)maxQ=t;
      steps++;
      [p0,p1,t0,t1]=[p1,k,t1,t];
      const [A,B,C]=f;
      f=[fval,3n*A*q*q+2n*B*q+C,3n*A*q+B,A];
      const positive=value(f,1n)>0n;
      lo=1n;hi=2n;
      while((value(f,hi)>0n)===positive){lo=hi;hi*=2n;}
      while(lo+1n<hi){
        const x=(lo+hi)/2n;
        if((value(f,x)>0n)===positive)lo=x;else hi=x;
      }
      q=lo;
    }
  }
  return {classes:jobs.length,convergents:steps,exactCubicHits:hits,integralThirdPoints:integral,
    oddWitnesses:[...witnesses],largestDenominator:String(maxQ)};
}

const digits=Number(process.argv[2]??1500);
if(!Number.isSafeInteger(digits)||digits<1)throw Error('expected positive decimal exponent');
const control=tangent([-3n,2n,6n],[-2n,-5n,1n],[19n,-6n,-4n],-1);
const check=convergents(control,[[44n,43n]],10n**15n,192n);
if(check.oddWitnesses.join()!=='-5,-3,7')throw Error('positive control failed');

const report=[];
const proven=new Set();
for(const row of input.cases){
  const [point,u,v]=[row.point,row.u,row.v].map(seq=>seq.map(BigInt));
  if(point.reduce((s,x)=>s+x**3n-x,0n)!==210768n)throw Error('invalid source point');
  const model=tangent(point,u,v,row.shift),factors=new Map();
  for(const raw of row.factors){
    const p=BigInt(raw);primeProof(p,proven);
    factors.set(p,(factors.get(p)??0)+1);
  }
  if(product(row.factors.map(BigInt))!==model.resultant) throw Error('wrong resultant factors');
  const slopeLowerBound=certifyComplexRoots(model,...row.radius);
  const {initial,changes,candidates}=sieveTargets(model,factors);
  const jobs=congruenceClasses(model,factors,candidates);
  if(candidates.includes(1n)||candidates.includes(-1n))throw Error('infinity chart requires replay');
  const result=convergents(model,jobs,10n**BigInt(digits),210768n);
  report.push({point:row.point,cubic:model.cubic.map(String),quadratic:model.quadratic.map(String),
    resultant:String(model.resultant),slopeLowerBound,initial,changes,allowedSignedTargets:candidates.length,...result});
}
console.log(JSON.stringify({digits,control:check,cases:report},null,2));
