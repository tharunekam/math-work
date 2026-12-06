import { root, mod, inv, modroots } from './complete-three-fibers.mjs';

const units=new Map, orbits=new Map;
const identity=()=>[1n,0n,0n,1n];

function multiply(a,b) {
  return [
    a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],
    a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3],
  ];
}

// The binary levels contain ordered products of completed 64-quotient blocks.
function continuedFractionMatrices() {
  const levels=[];
  let current=identity(), length=0;
  function append(a) {
    current=[current[0]*a+current[1],current[0],current[2]*a+current[3],current[2]];
    if(++length!==64) return;
    let block=current, level=0;
    while(levels[level]) {
      block=multiply(levels[level],block);
      levels[level++]=null;
    }
    levels[level]=block;
    current=identity();
    length=0;
  }
  function product() {
    let result=identity();
    for(let i=levels.length-1;i>=0;i--) if(levels[i]) result=multiply(result,levels[i]);
    return multiply(result,current);
  }
  return {append,product};
}

function normOneUnit(d) {
  if(units.has(d)) return units.get(d);
  const s=root(d), matrices=continuedFractionMatrices();
  let p=0n,q=1n,a=s;
  for(let count=1;;count++) {
    matrices.append(a);
    p=q*a-p;
    q=(d-p*p)/q;
    if(q===1n&&count%2===0) {
      const [P,,Q]=matrices.product();
      if(P*P-d*Q*Q!==1n) throw Error('Fundamental unit norm');
      const result=[P,Q];
      units.set(d,result);
      return result;
    }
    a=(s+p)/q;
  }
}

function normFactors(value) {
  const factors=[];
  for (let p=2n; p*p<=value; p+=p===2n?1n:2n) {
    if (value%p!==0n) continue;
    let exponent=0;
    do { value/=p; exponent++; } while (value%p===0n);
    factors.push([p,exponent]);
  }
  if (value>1n) factors.push([value,1]);
  return factors;
}

export function congruenceLines(d,k) {
  let lines=[[1n,0n]];
  for(const [p,e] of normFactors(k)) {
    const choices=[[1n,[0n]]];
    for(let j=1;j<=e;j++) {
      const m=p**BigInt(2*j), roots=modroots(d,p,2*j);
      if(roots.length) choices.push([m,roots]);
    }
    const next=[];
    for(const [n,z] of lines) for(const [m,roots] of choices) for(const t of roots) {
      const lift=m===1n?0n:mod((t-z)*inv(n,m),m);
      next.push([n*m,z+n*lift]);
    }
    lines=next;
  }
  return lines;
}

export function balancedOrbits(d,k) {
  if(k<=0n) throw Error('Positive norm parameter required');
  const cacheKey=d+','+k;
  if(orbits.has(cacheKey)) return orbits.get(cacheKey);
  const [P,Q]=normOneUnit(d),s=root(d),limit=k*P;
  const limitBits=limit.toString(2).length, representatives=new Map([[k,[k,0n]]]);
  for(const [m,z] of congruenceLines(d,k)) {
    const g=k/root(m),matrices=continuedFractionMatrices();
    let p=-z,q=m,sign=1n;
    let lower=1n,previous=0n,lowerBits=0,blockLength=0;
    for(let index=0;;index++) {
      const numerator=p+s+(q<0n?1n:0n);
      let a=numerator/q;
      if(numerator%q!==0n&&(numerator<0n)!==(q<0n)) a--;
      matrices.append(a);
      p=a*q-p;
      q=(d-p*p)/q;
      sign=-sign;
      if(q===sign) {
        const [A,,C]=matrices.product();
        const H=g*(m*A+z*C), V=g*C;
        if(C>0n&&H>0n&&H<limit) {
          if(H*H-d*V*V!==k*k) throw Error('Generalized Pell norm');
          representatives.set(H,[H,V]);
        }
      }
      if(index<2) continue;
      if(a<=0n) throw Error('Nonpositive regular continued-fraction quotient');
      [lower,previous]=[lower*a+previous,lower];
      if(++blockLength!==64) continue;
      lowerBits+=lower.toString(2).length-1;
      if(lowerBits>limitBits) break;
      lower=1n;
      previous=0n;
      blockLength=0;
    }
  }
  const result={P,Q,rs:[...representatives.values()].sort((u,v)=>u[0]<v[0]?-1:u[0]>v[0]?1:0)};
  orbits.set(cacheKey,result);
  return result;
}
