import { factor, mod, inv, root } from '../../../../projective-grids/complete-three-fibers.mjs';
import { balancedOrbits, congruenceLines } from '../../../../projective-grids/balanced-pell-orbits.mjs';
import { field, heightKernel } from './supported-height-utilities.mjs';

const primes = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47].map(BigInt);
const gcd = (a, b) => b ? gcd(b, a % b) : a;
const compare = (a, b) => a < b ? -1 : a > b ? 1 : 0;
function requireValue(condition, message) {
  if (!condition) throw Error(message);
}
function smoothParts(value) {
  const primePowers = [];
  let kernel = 1n;
  for (const p of primes) {
    let power = 1n, exponent = 0;
    while (value % p === 0n) {
      value /= p;
      power *= p;
      exponent++;
    }
    if (power > 1n) primePowers.push(power);
    if (exponent % 2) kernel *= p;
  }
  return {remainder: value, primePowers, kernel};
}

export function rectangles(raw) {
  const integers = new Set();
  for (const line of raw.trim().split('\n')) {
    const [u, v] = line.trim().split(/\s+/).map(BigInt);
    if (u === 1n && v >= 3n) integers.add(v);
    if (v === 1n && u >= 3n) integers.add(u);
  }
  let idempotents = 0;
  const rows = [];
  for (const n of integers) {
    const parts = smoothParts(n);
    requireValue(parts.remainder === 1n && smoothParts(n+1n).remainder === 1n, 'non-smooth consecutive pair');
    let unitary = [1n];
    for (const primePower of parts.primePowers) {
      unitary = unitary.concat(unitary.map(b => b * primePower));
    }
    idempotents += unitary.length;
    for (const b of unitary) {
      const k = n/b;
      if (b <= 1n || k <= 1n) continue;
      const h = k-inv(b%k,k), w=(1n+b*h)/k, a=b-w, delta=k-h;
      if (a <= 0n || w <= 0n || h <= 0n || delta <= 0n) continue;
      if (smoothParts(w).remainder !== 1n || smoothParts(delta).remainder !== 1n) continue;
      const rawValues = [w*delta, w*k, b*delta, n+1n];
      const expected = [1n+a*h, 1n+b*h, 1n+a*k, 1n+b*k];
      requireValue(rawValues.every((x,i) => x===expected[i]), 'rectangle identity');
      rows.push([a,b,h,k,...rawValues].map(String));
    }
  }
  return {consecutive:integers.size,idempotents,rows};
}

export function parameters(row) {
  const [a,b,h,k,U,V,P,Q] = row.map(BigInt), delta=k-h;
  requireValue((b-a)*k-b*h === 1n, 'determinant');
  const d1=smoothParts(k*delta).kernel, d2=smoothParts(b*delta*Q).kernel;
  const D=field(field(heightKernel(Number(h)),heightKernel(Number(k))),field(d1,d2));
  const r=root(k*delta*d1), T=root(h*k*d1*d2/D);
  requireValue(U*V===k*delta*(b-a)**2n && P*Q===b*delta*Q, 'square classes');
  requireValue(r*r===k*delta*d1 && T*T*D===h*k*d1*d2, 'norm scaling');
  return {a,b,h,k,delta,d1,d2,D,r,T,Xmod:k*d1};
}

function squareDivisors(n) {
  const f = [];
  for (let p=2n; p*p<=n; p+=p===2n?1n:2n) {
    let e=0;
    while (n%p===0n) { n/=p; e++; }
    if (e) f.push([p,e]);
  }
  if (n>1n) f.push([n,1]);
  let divisors=[1n];
  for (const [p,e] of f) {
    const next=[];
    for (let i=0; i<=2*e; i++) {
      for (const d of divisors) next.push(d*p**BigInt(i));
    }
    divisors=next;
  }
  return divisors;
}

// Enumerate X>0,Y>0 with X²-DY²=r² and X≤limit.
function positiveNorm(D,r,limit,accept) {
  let steps=0, lines=0, matches=0;
  if (D===1n) {
    for (const d of squareDivisors(r)) {
      const e=r*r/d;
      if (d>e || (d+e)%2n) continue;
      matches++;
      if (e>d && (e+d)/2n<=limit) accept((e+d)/2n,(e-d)/2n);
    }
    return {steps,lines,matches};
  }
  const s=root(D), ymax=root((limit*limit-r*r)/D);
  for (const [m,z] of congruenceLines(D,r)) {
    const g=r/root(m), denominatorLimit=ymax/g;
    let previousP=0n, currentP=1n, previousQ=1n, currentQ=0n;
    let p=-z, q=m;
    lines++;
    for (;;) {
      const numerator=p+s+(q<0n?1n:0n);
      let quotient=numerator/q;
      if (numerator%q && (numerator<0n)!==(q<0n)) quotient--;
      const A=quotient*currentP+previousP, C=quotient*currentQ+previousQ;
      steps++;
      if (C>denominatorLimit) break;
      const X=g*(m*A+z*C), Y=g*C;
      if (X>0n && X<=limit && Y>0n && X*X-D*Y*Y===r*r) {
        matches++;
        accept(X,Y);
      }
      [previousP,currentP,previousQ,currentQ]=[currentP,A,currentQ,C];
      p=quotient*q-p;
      q=(D-p*p)/q;
    }
  }
  return {steps,lines,matches};
}

export function bounded(row,limit,second=false) {
  const {b,h,k,delta,d1,d2,D,T,Xmod,r}=parameters(row), found=new Set();
  const cap=second ? root(k*k*d1*(1n+h*limit)) : 2n*h*k*limit+h+k;
  const stats=positiveNorm(D,second?r:delta,cap,(X,Y)=>{
    let c;
    if (second) {
      if (X%Xmod || Y%T) return;
      const u=X/Xmod,v=Y/T, value=d1*u*u-1n;
      if (value%h) return;
      c=value/h;
      requireValue(1n+k*c===d2*v*v,'norm reconstruction');
    } else {
      const value=X-h-k, divisor=2n*h*k;
      if (value%divisor) return;
      c=value/divisor;
      if (c<=b) return;
      for (const [x,d] of [[h,d1],[k,d2]]) {
        const t=1n+c*x;
        if (t%d || root(t/d)**2n!==t/d) return;
      }
    }
    if (c>b && c<=limit) found.add(c);
  });
  return {D:String(D),...stats,coeff:[...found].sort(compare).map(String)};
}

function powerProduct(seed,unit,n,D,M) {
  function multiply([a,b],[c,d]) {
    return [(a*c+D*b*d)%M,(a*d+b*c)%M];
  }
  let value=seed.map(v=>v%M), power=unit.map(v=>v%M);
  while (n) {
    if (n%2n) value=multiply(value,power);
    power=multiply(power,power);
    n/=2n;
  }
  return value;
}

function primePowersThrough(n,limit) {
  const out=[];
  for (let p=2n; p*p<=n; p+=p===2n?1n:2n) {
    if (n%p) continue;
    let m=1n;
    while (n%p===0n) {
      n/=p;
      if (m*p<=limit) m*=p;
    }
    if (m>1n) out.push(m);
  }
  if (n>1n && n<=limit) out.push(n);
  return out;
}
function allowedPowers(D,unit,seed,q,xDiv,yDiv,counts) {
  const modulus=Number(q), ax=Number(gcd(xDiv,q)), ay=Number(gcd(yDiv,q));
  const P=Number(unit.P%q), Q=Number(unit.Q%q), disc=Number(D%q);
  const firstX=Number(seed[0]%q), firstY=Number(seed[1]%q);
  let x=firstX,y=firstY,step=0;
  const good=[];
  requireValue(q<1000000n,'modular double precision');
  do {
    if (x%ax===0 && y%ay===0) good.push(BigInt(step));
    const nextX=(P*x+(Q*y%modulus)*disc)%modulus;
    y=(Q*x+P*y)%modulus;
    x=nextX;
    step++;
  } while (x!==firstX || y!==firstY);
  counts.conditions++;
  counts.states+=step;
  return {step:BigInt(step),good};
}
function commonExponent(conditions) {
  let classes=[0n], L=1n;
  for (const {step,good} of conditions.sort((a,b)=>a.good.length-b.good.length)) {
    if (BigInt(good.length)===step) continue;
    const g=gcd(step,L), K=step/g, M=L*K, inverse=K===1n?0n:inv((L/g)%K,K);
    const merged=new Set();
    for (const a of classes) for (const b of good) {
      if ((b-a)%g) continue;
      merged.add((a+L*mod((b-a)/g*inverse,K))%M);
    }
    classes=[...merged];
    L=M;
    if (!classes.length) break;
  }
  return classes.length>0;
}

export function decision(row,entry) {
  const {h,k,b,d1,d2,D,r,T,Xmod}=parameters(row);
  const counts={orbits:0,conditions:0,states:0};
  if (entry[0]==='single') {
    const c=BigInt(entry[1]);
    for (const [x,d] of [[h,d1],[k,d2]]) {
      const t=1n+x*c;
      requireValue(t%d===0n && root(t/d)**2n===t/d,'invalid positive coefficient');
    }
    requireValue(D>1n && c>b,'positive Pell family');
    return counts;
  }
  if (entry[0]==='split') {
    requireValue(D===1n,'split norm');
    return counts;
  }
  if (entry[0]==='local') {
    const q=BigInt(entry[1]);
    function residues(d) {
      const v=new Set();
      for (let y=0n;y<q;y++) v.add(d*y*y%q);
      return v;
    }
    const left=residues(d1), right=residues(d2);
    for (let c=0n;c<q;c++) {
      requireValue(!left.has((1n+h*c)%q) || !right.has((1n+k*c)%q),'locally admissible');
    }
    return counts;
  }
  const unit=balancedOrbits(D,r);
  counts.orbits=unit.rs.length;
  if (entry[0]==='infinite') {
    const [X,Y,n]=entry.slice(1).map(BigInt);
    requireValue(X>0n && Y>=0n && X*X-D*Y*Y===r*r && n>=0n,'seed');
    const [u,v]=powerProduct([X,Y],[unit.P,unit.Q],n,D,Xmod*T);
    requireValue(u%Xmod===0n && v%T===0n,'admissible exponent');
    return counts;
  }
  requireValue(entry[0]==='none' && entry[1].length===unit.rs.length,'representative count');
  for (const [index,message] of entry[1].entries()) {
    const [type,raw]=message.split(' '), q=BigInt(raw), seed=unit.rs[index];
    if (type==='local') {
      requireValue(allowedPowers(D,unit,seed,q,Xmod,T,counts).good.length===0,'single modulus');
    } else {
      requireValue(type==='crt','unknown rejection');
      const N=Xmod*T/gcd(Xmod,T), moduli=primePowersThrough(N,q);
      const conditions=moduli.map(m=>allowedPowers(D,unit,seed,m,Xmod,T,counts));
      requireValue(!commonExponent(conditions),'compatible modular exponents');
    }
  }
  return counts;
}

function exponentOf(value,prime,limit) {
  if (value===0n) return limit;
  let e=0;
  while (e<limit && value%prime===0n) {value/=prime;e++;}
  return e;
}
function primeDivisors(value) {
  const result=[];
  for (let p=2n;p*p<=value;p+=p===2n?1n:2n) {
    if (value%p) continue;
    result.push(p);
    while (value%p===0n) value/=p;
  }
  if (value>1n) result.push(value);
  return result;
}

// Return every exponent progression for every canonical positive-norm seed.
export function progressions(row) {
  const {D,r,T,Xmod}=parameters(row);
  if (D===1n) return [];
  const orbit=balancedOrbits(D,r), epsilon=[orbit.P,orbit.Q];
  const LCM=Xmod*T/gcd(Xmod,T), result=[];
  const maxExponent=LCM.toString(2).length;
  const specifications=primeDivisors(LCM).map(p=>[
    p,exponentOf(Xmod,p,maxExponent),exponentOf(T,p,maxExponent)
  ]);
  function multiply([x,y],[u,v],q) {
    return [(x*u+D*y*v)%q,(x*v+y*u)%q];
  }
  const power=(n,q)=>powerProduct([1n,0n],epsilon,n,D,q);

  for (const [index,seed] of orbit.rs.entries()) {
    let residue=0n,modulus=1n,possible=true;
    for (const [p,ex,ey] of specifications) {
      const cap=Math.max(ex,ey), shared=Math.min(exponentOf(seed[0],p,cap),exponentOf(seed[1],p,cap));
      const xPower=Math.max(0,ex-shared), yPower=Math.max(0,ey-shared);
      if (xPower && yPower) {possible=false;break;}
      if (!xPower && !yPower) continue;
      const axis=xPower?0:1, multiplier=xPower?D:1n;
      const primitive=seed.map(v=>v/p**BigInt(shared));
      let q=1n,at=0n,period=1n;
      for (let j=1;j<=Math.max(xPower,yPower);j++) {
        q*=p;
        let next=period;
        if (j===1) {
          let w=epsilon.map(v=>v%p);
          for (next=1n;multiplier*w[1]%p!==0n;next++) {
            w=multiply(w,epsilon,p);
            requireValue(next<=2n*p+2n,'residue-field period');
          }
        } else if (multiplier*power(period,q)[1]%q!==0n) {
          next=p*period;
          requireValue(multiplier*power(next,q)[1]%q===0n,'prime-power period');
        }
        const step=power(period,q);
        let value=multiply(primitive,power(at,q),q), hit=null;
        for (let i=0n;i<next/period;i++) {
          if (value[axis]===0n) {
            requireValue(hit===null,'distinct representatives for one axis');
            hit=at+i*period;
          }
          value=multiply(value,step,q);
        }
        if (hit===null) {possible=false;break;}
        at=hit;
        period=next;
      }
      if (!possible) break;
      const G=gcd(modulus,period), K=period/G;
      if ((at-residue)%G) {possible=false;break;}
      const m=K===1n?0n:mod((at-residue)/G*inv((modulus/G)%K,K),K);
      residue+=modulus*m;
      modulus*=K;
    }
    if (possible) result.push([index,String(residue),String(modulus)]);
  }
  return result;
}

export function readProgressions(row,classes,limit) {
  if (!classes.length) return {least:null,coeff:[]};
  const {b,h,k,d1,D,r,T,Xmod}=parameters(row);
  const unit=balancedOrbits(D,r),epsilon=[unit.P,unit.Q],values=new Set();
  let least=null;
  const cutoff=root(k*k*d1*(1n+h*limit))+1n;
  const positiveCutoff=root(k*k*d1*(1n+h*b))+1n;
  function iterate(seed,n,cap) {
    const clip=v=>v<cap?v:cap;
    function product([a,b],[c,d]) {
      return [clip(a*c+D*b*d),clip(a*d+b*c)];
    }
    let value=seed.map(clip),power=epsilon.map(clip);
    while (n) {
      if (n%2n) value=product(value,power);
      if (value[0]===cap) break;
      power=product(power,power);
      n/=2n;
    }
    return value;
  }
  for (const [index,at,modulus] of classes) {
    const seed=unit.rs[index], step=BigInt(modulus);
    let n=BigInt(at);
    while (iterate(seed,n,positiveCutoff)[0]<positiveCutoff) n+=step;
    if (!least || n<BigInt(least[1]) || (n===BigInt(least[1]) && index<least[0])) {
      least=[index,String(n)];
    }
    for (;;n+=step) {
      const [X,Y]=iterate(seed,n,cutoff);
      if (X>=cutoff) break;
      requireValue(X%Xmod===0n && Y%T===0n,'reconstructed exponent');
      const u=X/Xmod,value=d1*u*u-1n;
      requireValue(value%h===0n,'fractional coefficient');
      const c=value/h;
      requireValue(c>b && c<=limit,'coefficient interval');
      values.add(c);
    }
  }
  return {least,coeff:[...values].sort(compare).map(String)};
}

export function idempotentRectangles(raw) {
  const consecutive=new Set();
  for (const line of raw.trim().split('\n')) {
    const [left,right]=line.trim().split(/\s+/).map(BigInt);
    if (left===1n && right>=3n) consecutive.add(right);
    if (right===1n && left>=3n) consecutive.add(left);
  }
  const rows=[];
  let idempotents=0;
  for (const n of [...consecutive].sort(compare)) {
    let residues=[0n];
    for (const q of smoothParts(n).primePowers) {
      const other=n/q, increment=other*inv(other%q,q)%n;
      residues=residues.concat(residues.map(v=>(v+increment)%n));
    }
    idempotents+=residues.length;
    const Q=n+1n;
    for (const P of residues) {
      const V=Q-P;
      if (P<=1n || V<=1n) continue;
      if (smoothParts(P).remainder!==1n || smoothParts(V).remainder!==1n) continue;
      const U=P*V/n, h=gcd(U-1n,V-1n), a=(U-1n)/h, b=(V-1n)/h;
      requireValue(P*V%n===0n && a>0n && (P-1n)%a===0n,'idempotent incidence');
      const k=(P-1n)/a;
      requireValue(a<b && h<k && 1n+b*k===Q,'raw rectangle');
      rows.push([a,b,h,k,U,V,P,Q].map(String));
    }
  }
  return {consecutive:consecutive.size,idempotents,rows};
}
