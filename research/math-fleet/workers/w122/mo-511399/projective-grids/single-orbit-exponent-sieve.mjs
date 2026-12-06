import { orbit, powmod, exact } from './complete-three-fibers.mjs';

const abs = n => n < 0n ? -n : n;

function primeTable(limit) {
  const smallest = new Int32Array(limit + 2);
  const primes = [];
  for (let p = 2; p <= limit + 1; p++) {
    if (smallest[p]) continue;
    smallest[p] = p;
    if (p <= limit) primes.push(p);
    for (let j = p*p; j <= limit+1; j += p) {
      if (!smallest[j]) smallest[j] = p;
    }
  }
  return {smallest, primes};
}

function factorOrder(order, smallest) {
  const primes = [];
  let largestPower = 1;
  while (order > 1) {
    const p = smallest[order];
    let power = 1;
    while (order % p === 0) {
      order /= p;
      power *= p;
    }
    primes.push(p);
    largestPower = Math.max(largestPower, power);
  }
  return {primes, largestPower};
}

function inverse(a, p) {
  let b=p, u=1, v=0;
  while (b) {
    const q=Math.floor(a/b);
    [a,b]=[b,a-q*b];
    [u,v]=[v,u-q*v];
  }
  return (u%p+p)%p;
}

function isSquare(value, p) {
  if (value===0) return true;
  let n=(p-1)/2, res=1;
  while (n) {
    if (n%2) res=res*value%p;
    value=value*value%p;
    n=Math.floor(n/2);
  }
  return res===1;
}

// Arithmetic in F_p[sqrt(d)]. The prime cap keeps every intermediate below 2^53.
function powerUnit(p,d,P,Q,n) {
  let u=1,v=0;
  while(n) {
    if(n%2) [u,v]=[(u*P+(v*Q%p)*d)%p,(u*Q+v*P)%p];
    [P,Q]=[(P*P+(Q*Q%p)*d)%p,(2*P*Q)%p];
    n=Math.floor(n/2);
  }
  return [u,v];
}


function cubicIndexBound(abc) {
 const [a,b,c]=abc.map(BigInt),u=a*b,v=a*c,w=b*c,L=u+v+w,C=u*v+u*w+v*w;
 const alpha=81n*C-27n*L*L,disc=3n**12n*((u-v)*(u-w)*(v-w))**2n;
 if(disc<=0n||disc>=10n**140n||alpha<=-(10n**50n)||alpha>=10n**50n)throw Error('Cubic parameter range');
 return 10n**BigInt(90+disc.toString().length);
}
function exponentBound(fields, firstIndex, heights) {
  const first=BigInt(fields[firstIndex]);
  const other=fields.filter((_,i)=>i!==firstIndex).map(BigInt).reduce((a,b)=>a<b?a:b);
  const d=first>other?first:other;
  const heightBits=Math.max(...heights.map(x=>BigInt(x).toString(2).length));
  const bits=32n*(d+2n)*BigInt(d.toString(2).length+8)+8n*BigInt(heightBits)+256n;
  return (10n**18n*(256n*(bits+1n))**3n)**2n;
}

function primeCondition(p, first, d, a, b, heights, multipliers, smallest) {
  const prime=BigInt(p), radical=Number(d%prime);
  const P=Number(first.P%prime), Q=Number(first.Q%prime);
  const den=Number(2n*a*b%prime);
  const squareClasses=multipliers.map(x=>Number(BigInt(x)%prime));
  if(squareClasses.includes(0)) return null;
  let order;
  if(radical===0) {
    if(den!==0 || 2*p>=smallest.length) return null;
    order=2*p;
  } else {
    const character=powmod(BigInt(radical),BigInt((p-1)/2),prime)===1n?1:-1;
    order=p-character;
  }
  for(const q of factorOrder(order,smallest).primes) {
    while(order%q===0) {
      const [x,y]=powerUnit(p,radical,P,Q,order/q);
      if(x!==1||y!==0) break;
      order/=q;
    }
  }
  return {p,prime,radical,P,Q,order,stage:factorOrder(order,smallest).largestPower,
    den,invDen:den?inverse(den,p):0,off:Number((a+b)%prime),
    heights:heights.map(x=>Number(BigInt(x)%prime)),inverseClasses:squareClasses.map(x=>inverse(x,p))};
}

function passes(condition,H,squares) {
  const {p,den,off,invDen,heights,inverseClasses}=condition;
  if(!den) return H===off;
  const x=(H-off+p)%p*invDen%p;
  return heights.every((h,i)=>{
    const value=((1+h*x)%p)*inverseClasses[i]%p;
    return squares?Boolean(squares[value]):isSquare(value,p);
  });
}

function filterOrbits(active,condition) {
  const {p,prime,radical,P,Q,order}=condition;
  const count=active.reduce((n,row)=>n+row.ns.length,0);
  const squares=count*16>p?new Uint8Array(p):null;
  if(squares) for(let j=0;j<p;j++) squares[j*j%p]=1;
  const images=new Map, modulus=BigInt(order);
  let work=0;
  for(const row of active) {
    const su=Number(row.u%prime), sv=Number(row.v%prime);
    row.ns=row.ns.filter(n=>{
      const residue=Number(n%modulus);
      if(!images.has(residue)) images.set(residue,powerUnit(p,radical,P,Q,residue));
      const [x,y]=images.get(residue);
      work++;
      return passes(condition,(su*x+(sv*y%p)*radical)%p,squares);
    });
  }
  return work;
}

export function firstSieve(row, primeCap=65000, stageCap=850, nodeCap=100000, buildOrbits=orbit, useCubicBound=false) {
  if(primeCap>1000000 || stageCap>primeCap) throw Error('Unsupported exact arithmetic range');
  const {X:heights,ds:multipliers,D:fields,per:periods}=row;
  const firstIndex=periods.indexOf(Math.min(...periods));
  const [i,j]=[[0,1],[0,2],[1,2]][firstIndex];
  const d=BigInt(fields[firstIndex]),a=BigInt(heights[i]),b=BigInt(heights[j]);
  const first=buildOrbits(d,abs(b-a));
  const bound=useCubicBound?cubicIndexBound(heights):exponentBound(fields,firstIndex,heights);
  const {smallest,primes}=primeTable(primeCap), conditions=[];
  const stages=Array.from({length:stageCap+1},()=>[]);
  for(const p of primes) {
    if(p===2) continue;
    const condition=primeCondition(p,first,d,a,b,heights,multipliers,smallest);
    if(!condition) continue;
    conditions.push(condition);
    if(condition.stage<=stageCap) stages[condition.stage].push(condition);
  }
  let active=first.rs.map(([u,v],idx)=>({idx,u,v,ns:[0n]}));
  let L=1n, work=0, largest=0, at=0;
  for(let h=1;h<=stageCap&&active.length;h++) {
    const p=h>1?smallest[h]:1;
    let f=h;
    while(f>1&&f%p===0) f/=p;
    if(h>1&&f===1) {
      const old=L;
      L*=BigInt(p);
      for(const row of active) {
        if(row.ns.length*p>nodeCap) throw Error('Exponent residue allocation limit');
        const next=[];
        for(const n of row.ns) for(let j=0;j<p;j++) {
          const v=n+BigInt(j)*old;
          if(v<bound) next.push(v);
        }
        row.ns=next;
      }
      active=active.filter(r=>r.ns.length);
    }
    for(const condition of stages[h]) {
      if(!active.length) break;
      work+=filterOrbits(active,condition);
      active=active.filter(r=>r.ns.length);
    }
    at=h;
    for(const row of active) largest=Math.max(largest,row.ns.length);
    if(L>=bound) break;
  }
  if(active.length&&L<bound) throw Error('The exponent modulus has not reached the Matveev cutoff');
  const solutions=new Set, indices=[];
  for(const residual of active) for(const n of residual.ns) {
    if(n>5000n) {
      // L exceeds the cutoff, so this is now one particular integer exponent.
      const test={...residual,ns:[n]};
      for(const condition of conditions) {
        filterOrbits([test],condition);
        if(!test.ns.length) break;
      }
      if(test.ns.length) throw Error('A large exact exponent still survives');
      continue;
    }
    let {u,v}=residual;
    for(let k=0n;k<n;k++) [u,v]=[first.P*u+d*first.Q*v, first.Q*u+first.P*v];
    const num=u-a-b,den=2n*a*b;
    if(num<=0n||num%den) continue;
    const x=num/den;
    if(exact(heights,multipliers,x)) {
      solutions.add(String(x));
      indices.push([residual.idx,String(n)]);
    }
  }
  return {status:'closed',at,L:String(L),bound:String(bound),work,largest,
    orbits:first.rs.length,indices,solutions:[...solutions]};
}

// Shared by the large-period marked-orbit verifier.
export { primeTable, primeCondition, filterOrbits, exponentBound };
