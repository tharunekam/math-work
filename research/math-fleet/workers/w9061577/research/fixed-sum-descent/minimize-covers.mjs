import { readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { verifyCovariants } from './covariants.mjs';

const binomial = [[1n], [1n, 1n], [1n, 2n, 1n], [1n, 3n, 3n, 1n], [1n, 4n, 6n, 4n, 1n]];
const abs = x => x < 0n ? -x : x;
const mod = (x, p) => (x % p + p) % p;
const score = f => f.reduce((sum, a) => sum + abs(a), 0n);
const sortInts = (a, b) => a < b ? -1 : a > b ? 1 : 0;

function valuation(x, p) {
  if (x === 0n) return Infinity;
  let exponent = 0;
  while (x % p === 0n) { x /= p; exponent++; }
  return exponent;
}

function evaluate(f, s, t = 1n) {
  return f.reduce((sum, a, i) => sum + a * s ** BigInt(i) * t ** BigInt(f.length - 1 - i), 0n);
}

function substitute(f, h, p = 1n) {
  // f(ps+ht,t), in increasing degree in s.
  return f.map((_, i) => f.slice(i).reduce((sum, a, k) =>
    sum + a * binomial[i + k][i] * h ** BigInt(k), 0n) * p ** BigInt(i));
}

function criticalIntegers(f) {
  while (f.length && f.at(-1) === 0n) f = f.slice(0, -1);
  if (f.length <= 1) return [];
  const derivative = f.slice(1).map((x, i) => x * BigInt(i + 1));
  const mids = criticalIntegers(derivative);
  const bound = 2n + f.slice(0, -1).reduce((best, x) => best > abs(x) ? best : abs(x), 0n) / abs(f.at(-1));
  const points = new Set([-bound, bound]);
  for (const m of mids) for (const n of [m-1n, m, m+1n, m+2n]) if (n > -bound && n < bound) points.add(n);
  const ordered = [...points].sort(sortInts);
  const result = new Set(mids);
  for (let i = 1; i < ordered.length; i++) {
    let low = ordered[i-1], high = ordered[i];
    const v = evaluate(f, low), w = evaluate(f, high);
    if (v === 0n) result.add(low);
    if (w === 0n) result.add(high);
    if (v * w >= 0n) continue;
    while (high - low > 1n) {
      const mid = low + (high - low)/2n;
      if (v * evaluate(f, mid) > 0n) low = mid;
      else high = mid;
    }
    result.add(low); result.add(high);
  }
  return [...result];
}

function inverse(a, p) {
  let u=mod(a,p), v=p, r=1n, s=0n;
  while (v) {
    const q=u/v;
    [u,v]=[v,u%v]; [r,s]=[s,r-q*s];
  }
  if (u!==1n) throw Error('prime hint has noninvertible coefficient');
  return mod(r,p);
}

function trim(f, p) {
  f = f.map(x => mod(x,p));
  while (f.length && f.at(-1) === 0n) f.pop();
  return f;
}

function polyGcd(a, b, p) {
  while (b.length) {
    let r = a.slice();
    while (r.length >= b.length) {
      const c = mod(r.at(-1)*inverse(b.at(-1),p),p), k = r.length-b.length;
      for (let i=0; i<b.length; i++) r[k+i] -= c*b[i];
      r = trim(r,p);
    }
    [a,b] = [b,r];
  }
  return a;
}

function repeatedRootHints(f, p) {
  if (p < 1000n) return Array.from({length:Number(p)}, (_,i)=>BigInt(i));
  const w = trim(f,p), derivative = g => trim(g.slice(1).map((x,i)=>x*BigInt(i+1)),p);
  if (w.length <= 1) return [];
  const first = polyGcd(w, derivative(w), p);
  const second = polyGcd(first, derivative(first), p);
  const roots = [];
  for (const d of [first,second]) if (d.length===2) roots.push(mod(-d[0]*inverse(d[1],p),p));
  if (second.length===3) roots.push(mod(-second[1]*inverse(2n*second[2],p),p));
  if (w.length===5) roots.push(mod(-w[3]*inverse(4n*w[4],p),p));
  return [...new Set(roots)];
}

function shrinkCover(original, primes) {
  let f=original.slice(), matrix=[1n,0n,0n,1n], scale=1n;
  function act(reverse,h,p,divisor) {
    let [a,b,c,d]=matrix;
    if (reverse) { f=f.slice().reverse(); [a,b,c,d]=[b,a,d,c]; }
    f=substitute(f,h,p).map(x=>{
      if (x%divisor) throw Error('inexact square division');
      return x/divisor;
    });
    matrix=[p*a,h*a+b,p*c,h*c+d];
    scale*=divisor;
  }
  function shrinkReal() {
    for (let turn=0; turn<300; turn++) {
      let best=score(f), move=null;
      for (const reverse of [false,true]) {
        const w=reverse?f.slice().reverse():f;
        if (!w[4]) continue;
        const hints=criticalIntegers(w).flatMap(x=>[x-1n,x,x+1n]);
        for (const h of new Set(hints)) {
          const value=score(substitute(w,h));
          if (value*10000n < best*9999n) { best=value; move=[reverse,h]; }
        }
      }
      if (!move) return;
      act(...move,1n,1n);
    }
  }
  shrinkReal();
  for (const p of primes) { if (p < 2n) throw Error('prime hints must exceed one'); }
  for (const p of primes) for (let turn=0; turn<100; turn++) {
    const content=Math.min(...f.map(x=>valuation(x,p)));
    if (content>=2) { act(false,0n,1n,p**BigInt(content-content%2)); continue; }
    let best=0,move=null;
    for (const reverse of [false,true]) {
      const w=reverse?f.slice().reverse():f;
      for (const h of repeatedRootHints(w.map(x=>x/(p**BigInt(content))),p)) {
        const v=Math.min(...substitute(w,h,p).map(x=>valuation(x,p)));
        const even=v-v%2;
        if (even>=4 && even>best) { best=even; move=[reverse,h,p,p**BigInt(even)]; }
      }
    }
    if (!move) break;
    act(...move); shrinkReal();
  }
  shrinkReal();
  return {f,matrix,scale};
}

function checkTransport(f0,g0,b0,f,g,b,matrix,scale) {
  const [m00,m01,m10,m11]=matrix;
  if (m00*m11===m01*m10 || scale<=0n || integerSqrt(scale)**2n!==scale) throw Error('invalid transport');
  for (const s of [-2n,-1n,0n,1n,2n]) {
    // Five evaluations determine a rational binary quartic exactly.
    if (evaluate(f0,m00*s+m01,m10*s+m11)!==scale*evaluate(f,s) ||
        b*evaluate(g0,m00*s+m01,m10*s+m11)!==b0*scale*evaluate(g,s)) throw Error('map mismatch');
  }
}

function integerSqrt(n) {
  if (n<0n) throw Error('negative square root');
  if (!n) return 0n;
  let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for (;;) { const b=(a+n/a)/2n; if (b>=a) return a; a=b; }
}

function parseMaps(raw) {
  // The native exporter writes arrays of integers; reject other JSON token types.
  if (!/^[\s\[\],0-9-]+$/.test(raw)) throw Error('expected bare JSON integer arrays');
  return JSON.parse(raw.replace(/-?\d+/g, v=>'"'+v+'"')).map(([id,f,g,b])=>{
    if (f.length!==5 || g.length!==5 || BigInt(b)<=0n) throw Error('invalid source row');
    return [Number(id), f.map(BigInt), g.map(BigInt), BigInt(b)];
  });
}

function localExclusions(row,j) {
  // A primitive projective pair is either (x,1) or (1,px) up to unit scaling.
  // F must be square and G/(BF) must equal -6j times an odd integer.
  const gcd=(a,b)=>b?gcd(b,a%b):abs(a);
  const t=6n*abs(BigInt(j)), b=BigInt(row.B), f=row.F.map(BigInt), g=row.G.map(BigInt);
  let rem=t, primes=[];
  for (let p=2n; p*p<=rem; p++) if (rem%p===0n) {
    primes.push(p); while (rem%p===0n) rem/=p;
  }
  if (rem>1n) primes.push(rem);
  const excluded=[];
  for (const p of primes) for (let m=p; m<=20000n; m*=p) {
    const squares=new Set();
    for (let x=0n; x<m; x++) squares.add(x*x%m);
    const fs=f.map(v=>mod(v,m)), gs=g.map(v=>mod(v,m));
    const possible=(r,ff,gg)=>{
      let u=0n, v=0n;
      for (let i=4; i>=0; i--) { u=(u*r+ff[i])%m; v=(v*r+gg[i])%m; }
      return squares.has(u) && (v-t*b*u)%gcd(m,2n*t*b*u)===0n;
    };
    let live=false;
    for (let x=0n; !live && x<m; x++) live=possible(x,fs,gs);
    fs.reverse(); gs.reverse();
    for (let x=0n; !live && x<m; x+=p) live=possible(x,fs,gs);
    if (!live) { excluded.push(String(m)); break; }
  }
  return excluded;
}

function shrinkRows(rows,n,j,extra,auto,local=false) {
  const models=[];
  for (const [id,f0,g0,b0] of rows) {
    const primes=new Set([2n,3n,...extra]);
    if (auto && b0>1n) {
      const root=integerSqrt(b0), toFactor=root*root===b0?root:b0;
      try {
        const result=execFileSync('factor',[String(toFactor)],{encoding:'utf8',timeout:15000});
        for (const p of result.trim().split(':')[1].trim().split(/\s+/)) if (p) primes.add(BigInt(p));
      } catch (error) {
        // The prime list only guides search. Every returned matrix is independently checked.
        console.error('Class '+id+': factor unavailable or timed out; using explicit prime hints');
      }
    }
    let {f,matrix,scale}=shrinkCover(f0,[...primes].sort(sortInts));
    // A further p-dilation with square division at least p^4 forces p^4 to divide I.
    // Here I=3 w^2. Its fourth-power prime divisors may survive with B already 1.
    const [c0,c1,c2,c3,c4]=f;
    const I=12n*c4*c0-3n*c3*c1+c2*c2, w=integerSqrt(I/3n);
    if (I!==3n*w*w) throw Error('unexpected quartic invariant');
    if (auto && w>1n) {
      let additional=[];
      try {
        const got=execFileSync('factor',[String(w)],{encoding:'utf8',timeout:15000});
        additional=[...new Set(got.trim().split(':')[1].trim().split(/\s+/))]
          .filter(x=>x && valuation(I,BigInt(x))>=4).map(BigInt).sort(sortInts);
      } catch (error) {
        console.error('Class '+id+': invariant factorization timed out; keeping verified initial model');
      }
      if (additional.length) {
        const step=shrinkCover(f,additional), [h,k,l,o]=step.matrix, [u,v,x,y]=matrix;
        f=step.f; matrix=[u*h+v*l,u*k+v*o,x*h+y*l,x*k+y*o]; scale*=step.scale;
      }
    }
    const cov=verifyCovariants(n,j,f.slice().reverse().map(String));
    const g=cov.G.slice().reverse().map(BigInt), b=BigInt(cov.B);
    checkTransport(f0,g0,b0,f,g,b,matrix,scale);
    const row={id,F:f.map(String),G:g.map(String),B:String(b),M:matrix.map(String),square:String(scale)};
    if (local) row.excludedModuli=localExclusions(row,j);
    models.push(row);
  }
  return models;
}

// Usage: node minimize-covers.mjs <n> <j> <maps.json> [--no-factor] [--local] [extra-prime ...]
const [n,j,input,...options]=process.argv.slice(2);
if (!input) throw Error('usage: node minimize-covers.mjs n j maps.json [--no-factor] [--local] [extra-prime ...]');
if (BigInt(j)===0n) throw Error('the midpoint must be nonzero');
const rows=parseMaps(readFileSync(input,'utf8'));
const models=shrinkRows(rows,n,j,options.filter(x=>!['--no-factor','--local'].includes(x)).map(BigInt),!options.includes('--no-factor'),options.includes('--local'));
console.log(JSON.stringify(models,null,2));
