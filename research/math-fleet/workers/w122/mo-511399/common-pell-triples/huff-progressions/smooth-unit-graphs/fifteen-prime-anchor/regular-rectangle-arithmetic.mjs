import {balancedOrbits} from '../../../../projective-grids/balanced-pell-orbits.mjs';
import {parameters} from './rectangle-arithmetic.mjs';

function insist(condition,message) {
  if (!condition) throw Error(message);
}
function mod(x,m) { return (x%m+m)%m; }
function gcd(x,y) { return y?gcd(y,x%y):x; }
function inverse(x,m) {
  if (m===1n) return 0n;
  let a=x,b=m,u=1n,v=0n;
  while (b) {
    const q=a/b;
    [a,b]=[b,a%b]; [u,v]=[v,u-q*v];
  }
  insist(a===1n,'CRT inverse');
  return mod(u,m);
}
function primePowers(n) {
  const out=[];
  for (let p=2n;p*p<=n;p+=p===2n?1n:2n) {
    let q=1n;
    while (n%p===0n) { n/=p;q*=p; }
    if (q>1n) out.push(q);
  }
  if (n>1n) out.push(n);
  return out;
}
function unitArithmetic(D,unit) {
  function mul([x,y],[z,w],m) {
    return [(x*z+D*y*w)%m,(x*w+y*z)%m];
  }
  function power(n,m) {
    let x=[1n,0n],base=[unit.P%m,unit.Q%m];
    while (n) {
      if (n%2n) x=mul(x,base,m);
      base=mul(base,base,m);
      n/=2n;
    }
    return x;
  }
  return {mul,power};
}
function join(residues,period,good,length,opposite=false) {
  let X=residues,Y=good,A=period,B=length;
  if (opposite) { [X,Y]=[Y,X];[A,B]=[B,A]; }
  const g=gcd(A,B),K=B/g,L=A*K,I=inverse((A/g)%K,K),out=new Set();
  for (const x of X) for (const y of Y) {
    if ((y-x)%g===0n) out.add(mod(x+A*mod((y-x)/g*I,K),L));
  }
  return {period:L,residues:[...out]};
}

export function regularClasses(row,classes) {
  if (!classes.length) return [];
  const {a,b,h,k,d1,D,r}=parameters(row), unit=balancedOrbits(D,r);
  const {mul,power}=unitArithmetic(D,unit);
  const ab=a*b,base=h*k*k*d1,N=base*ab,hk=h*k,moduli=primePowers(ab);
  function coefficient(seed,n) {
    const [X]=mul(unit.rs[seed],power(n,N),N);
    const numerator=mod(X*X-k*k*d1,N);
    insist(numerator%base===0n,'coefficient integrality');
    return numerator/base;
  }
  const result=[];
  for (const [seed,at,step] of classes) {
    const n=BigInt(at),s=BigInt(step),first=coefficient(seed,n),next=coefficient(seed,n+s);
    const P=power(2n*s,hk*ab)[0],term=(P-1n)*(h+k);
    insist(term%hk===0n,'integral affine recurrence');
    const trace=2n*P%ab,constant=mod(term/hk,ab);
    insist(coefficient(seed,n+2n*s)===mod(trace*next-first+constant,ab),'third term');
    let period=1n,residues=[0n],work=0;
    const local=[];
    for (const bigQ of moduli) {
      const q=Number(bigQ),target=Number((a+b)%bigQ);
      insist(q*q+2*q<Number.MAX_SAFE_INTEGER,'exact modular arithmetic');
      const L=Number(trace%bigQ),K=Number(constant%bigQ);
      const start=Number(first%bigQ),second=Number(next%bigQ);
      let x=start,y=second,count=0;
      const good=[];
      do {
        if (x===target) good.push(BigInt(count));
        const z=(L*y-x+K+q)%q;
        x=y;y=z;count++;
      } while (x!==start || y!==second);
      local.push([q,count,good.length]);work+=count;
      if (!good.length) { residues=[];break; }
      if (good.length===count) continue;
      ({residues,period}=join(residues,period,good,BigInt(count)));
      if (!residues.length) break;
    }
    result.push({seed,at,step,period:String(period),residues:residues.map(String),local,work});
  }
  return result;
}

// Check every local period directly in the norm coordinates. This route does
// not use the inhomogeneous coefficient recurrence.
export function checkDirect(row,classes,receipt) {
  if (!classes.length) { insist(receipt.length===0,'empty rectangle');return; }
  const {a,b,h,k,d1,D,r}=parameters(row),unit=balancedOrbits(D,r);
  const {mul,power}=unitArithmetic(D,unit),scale=h*k*k*d1,moduli=primePowers(a*b);
  for (const [j,rec] of receipt.entries()) {
    const [seed,at,step]=classes[j];
    insist(seed===rec.seed && at===rec.at && step===rec.step,'starting progression');
    let period=1n,residues=[0n];
    for (const [z,[q,count,size]] of rec.local.entries()) {
      const Q=BigInt(q),N=scale*Q;
      insist(Q===moduli[z],'prime power');
      const advance=power(BigInt(step),N);
      let value=mul(unit.rs[seed],power(BigInt(at),N),N),previous=null;
      const first=[],hits=[];
      for (let t=0;t<count+2;t++) {
        const numerator=mod(value[0]**2n-k*k*d1,N);
        insist(numerator%scale===0n,'direct normalization');
        const c=numerator/scale;
        if (t<2) first.push(c);
        if (t>=2 && t<count+1) insist(!(previous===first[0] && c===first[1]),'early return');
        if (t>=count) insist(c===first[t-count],'terminal return');
        if (t<count && c===(a+b)%Q) hits.push(BigInt(t));
        previous=c;value=mul(value,advance,N);
      }
      insist(hits.length===size,'direct residue count');
      if (!hits.length) {residues=[];break;}
      if (hits.length===count) continue;
      ({residues,period}=join(residues,period,hits,BigInt(count),true));
      if (!residues.length) break;
    }
    if (residues.length) insist(rec.local.length===moduli.length,'complete modulus set');
    insist(String(period)===rec.period,'direct period');
    insist(JSON.stringify(residues.map(String).sort())===JSON.stringify(rec.residues.slice().sort()),'direct classes');
  }
}
