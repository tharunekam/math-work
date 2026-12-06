import { balancedOrbits } from '../projective-grids/balanced-pell-orbits.mjs';
import { compactOrbits } from './compact-pell-residues.mjs';
import { normResidues } from './norm-seed-residues.mjs';
import { verifyRamifiedUnitExclusion } from './ramified-unit-exclusion.mjs';

function primeSupport(n) {
  const primes=[];
  for(let d=2n;d*d<=n;d+=d===2n?1n:2n) {
    if(n%d) continue;
    primes.push(d);
    while(n%d===0n) n/=d;
  }
  if(n>1n) primes.push(n);
  return primes;
}
function gcd(a,b) {while(b) [a,b]=[b,a%b];return a}
function divisors(primes) {
  let values=[1n];
  for(const p of new Set(primes)) values=values.concat(values.map(d=>d*p));
  return values;
}
function localClasses(coefficients, extraLocalModuli, valuationPrimes=[]) {
  const [a,b,c]=coefficients;
  const first=primeSupport(b-a),second=primeSupport(c-a),third=primeSupport(c-b);
  const finalSupport=new Set(divisors([...second,...third]));
  let twists=[];
  for(const d of divisors([...first,...second]))for(const e of divisors([...first,...third])) {
    const g=gcd(d,e),f=(d/g)*(e/g);
    if(finalSupport.has(f)) twists.push([d,e,f]);
  }
  const tests=[64,81,125,49,121,169,289,361,529,841,961,1369];
  for (const m of extraLocalModuli) {
    if (!Number.isInteger(m) || m<2 || m>20000) throw Error('Invalid extra local modulus');
    tests.push(m);
  }
  for (const p of new Set([...first,...second,...third])) if(p<20000n)tests.push(Number(p));
  for(const m of tests) twists=twists.filter(t=>{
    const good=admissible(t,m,1n,0n,m,coefficients);
    return good.some(Boolean);
  });
  for (const p of valuationPrimes) {
    if (p<=2 || p>200000 || !prime(p)) throw Error('Invalid valuation-test prime');
    const P=BigInt(p);
    for (const [i,j] of [[0,1],[0,2],[1,2]]) {
      let gap=coefficients[j]-coefficients[i], order=0;
      while (gap%P===0n) { gap/=P; order++; }
      if (!order) continue;
      twists=twists.filter(t=>{
        const di=t[i]%P===0n?1:0, dj=t[j]%P===0n?1:0;
        if (di!==dj || di===order%2) return true;
        const strip=di?P:1n;
        let a=Number((t[i]/strip)*(t[j]/strip)%P), z=1;
        for(let n=(p-1)/2;n;n=Math.floor(n/2),a=a*a%p) if(n%2)z=z*a%p;
        return z===1;
      });
    }
  }
  return twists;
}
function admissible(t,m,slope,intercept,n,coefficients) {
  const ok=new Uint8Array(n),sq=twistTables(t,m);
  const a=Number(slope%BigInt(n)),b=Number(intercept%BigInt(n)),c=Number(coefficients[2]%BigInt(m));
  const first=Number(coefficients[0]%BigInt(m)),middle=Number(coefficients[1]%BigInt(m));
  for(let x=0;x<m;x++) if(sq[0][(first*x+1)%m]&&sq[1][(middle*x+1)%m]&&sq[2][(c*x+1)%m]) ok[(a*x+b)%n]=1;
  return ok;
}
function prime(n) {
  if (!Number.isInteger(n) || n<2) return false;
  for(let d=2;d*d<=n;d++) if(n%d===0) return false;
  return true;
}

function twistTables(t,m) {
  return t.map(value=>{
    const d=Number(BigInt(value)%BigInt(m));
    const list=new Uint8Array(m);
    for(let k=0;k<m;k++)list[(d%m)*(k*k%m)%m]=1;
    return list;
  });
}

function mul(left,right,D,m) {
  return [(left[0]*right[0]+(D*left[1]%m)*right[1])%m,(left[0]*right[1]+left[1]*right[0])%m];
}

function pow(pair,e,D,m) {
  let result=[1,0];
  while(e>0n){
    if(e%2n===1n)result=mul(result,pair,D,m);
    pair=mul(pair,pair,D,m);
    e/=2n;
  }
  return result;
}

function pairMod(pair,m) {
  return pair.map(x=>Number((BigInt(x)%BigInt(m)+BigInt(m))%BigInt(m)));
}

function baseClasses(t,unit,seed,moduli,field) {
  const L=720720,allowed=new Uint8Array(L).fill(1);
  for(const m of moduli){
    if(!Number.isInteger(m)||m<2||m>field.baseLimit)throw Error('Invalid initial modulus');
    const n=field.baseMultiplier&&m%field.baseMultiplier===0?field.baseMultiplier*m:m;
    const D=Number(field.D%BigInt(n)),good=admissible(t,m,field.slope,field.intercept,n,field.coefficients);
    const origin=pairMod(seed,n),step=pairMod(unit,n),cycle=[];
    let a=origin;
    do {
      cycle.push(good[a[0]]);
      a=mul(a,step,D,n);
      if(cycle.length>4*n+2)throw Error('Unclosed initial period');
    } while(String(a)!==String(origin));
    if(L%cycle.length)throw Error('Period does not divide initial modulus');
    for(let i=0;i<L;i++) if(allowed[i]&&!cycle[i%cycle.length]) allowed[i]=0;
  }
  const out=[];
  for(let i=0;i<L;i++)if(allowed[i])out.push(i);
  return out;
}

function modularLift(t,unit,seed,initial,cert,field,indexExponent) {
  const signed=initial.map(x=>x>360360?x-720720:x);
  if(signed.some(k=>Math.abs(k)>field.maxRef)||String(signed)!==String(cert.refs))throw Error('Unexpected initial classes');
  let M=720720n;
  for(const {q,primes} of cert.rows){
    if(!prime(q)||q>4000)throw Error('Invalid index prime');
    const allowed=signed.map(()=>new Uint8Array(q).fill(1));
    for(const p of primes){
      if(p>200000||p<=5||!prime(p))throw Error('Invalid test prime');
      const D=Number(field.D%BigInt(p)),start=pairMod(seed,p),u=pairMod(unit,p),step=pow(u,M,D,p);
      const good=admissible(t,p,field.slope,field.intercept,p,field.coefficients);
      for(let j=0;j<signed.length;j++){
        const inv=[u[0],(p-u[1])%p],k=signed[j];
        const original=mul(start,pow(k<0?inv:u,BigInt(Math.abs(k)),D,p),D,p);
        let v=original;
        for(let l=0;l<q;l++){
          if(!good[v[0]])allowed[j][l]=0;
          v=mul(v,step,D,p);
        }
        if(String(v)!==String(original))throw Error('Lift period');
      }
    }
    if(!allowed.every(row=>row[0]===1&&row.slice(1).every(v=>v===0)))throw Error('Lift leaves nonzero quotient');
    M*=BigInt(q);
  }
  if(M.toString()!==cert.M || M<=10n**BigInt(indexExponent)+1n)throw Error('Insufficient index divisor');
  return signed.filter(k=>k>=0);
}

function intRoot(n){
  if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const next=(x+n/x)/2n;if(next>=x)return x;x=next}
}


export function verifyChangingFiber({coefficients,expected,indexExponent,compactIndices=[],firstOnly=false,baseLimit=2500,maxRef=1,extraLocalModuli=[],valuationPrimes=[]},certificates) {
  const classes=localClasses(coefficients,extraLocalModuli,valuationPrimes),[a,b,c]=coefficients, marks=new Map();
  if(classes.length!==certificates.length)throw Error('Square-class coverage');
  const byTwist=new Map(certificates.map(cert=>[String(cert.twist),cert]));
  let orbits=0,lifted=0,tests=0,splits=0;
  for(let i=0;i<classes.length;i++){
    const twist=classes[i],cert=byTwist.get(String(twist));
    if(!cert)throw Error('Missing square-class certificate');
    const useFirst=firstOnly||twist[0]!==((c-1n)/b);
    const factor=useFirst?gcd(2n,a+b):gcd(2n,b+c);
    const field=useFirst? {D:a*b*twist[2],slope:2n*a*b/factor,intercept:(a+b)/factor,k:(b-a)/factor}
                        : {D:b*c*twist[0],slope:2n*b*c/factor,intercept:(b+c)/factor,k:(c-b)/factor};
    field.coefficients=coefficients;field.baseLimit=baseLimit;field.maxRef=maxRef;
    if (cert.unitObstruction) {
      if (cert.orbits.length) throw Error('Unexpected orbits on an excluded class');
      verifyRamifiedUnitExclusion(field,twist,cert.unitObstruction);
      continue;
    }
    function record(U){
      if((U-field.intercept)%field.slope)return;
      const x=(U-field.intercept)/field.slope;if(x<0n)return;
      const f=coefficients.reduce((v,h)=>v*(h*x+1n),1n),y=intRoot(f);
      if(y*y===f)marks.set(String(x),String(y));
    }
    const square=intRoot(field.D);
    if(square*square===field.D){
      if(cert.orbits.length)throw Error('Unexpected Pell sequence on a split field');
      splits++;
      for(let z=1n;z<=field.k;z++){
        const norm=field.k**2n;if(norm%z)continue;
        const w=norm/z;if((w+z)%2n||(w-z)%(2n*square))continue;
        record((w+z)/2n);
      }
      continue;
    }
    field.baseMultiplier=useFirst?Number(field.slope):0;
    const isCompact=compactIndices.includes(i)||cert.period!==undefined;
    let orbit;
    if(isCompact){
      const m=[...new Set(cert.orbits.flatMap(branch=>branch.base_tests))];
      const moduli=m.map(p=>field.baseMultiplier&&p%field.baseMultiplier===0?field.baseMultiplier*p:p);
      orbit=cert.period===undefined?compactOrbits(field.D,field.k,moduli,800000000):
        normResidues(field.D,field.k,moduli,cert.period);
    }else orbit=balancedOrbits(field.D,field.k);
    const {P,Q,rs}=orbit,unit=[P,Q];
    const normError=P*P-field.D*Q*Q-1n;
    if((isCompact?normError%orbit.modulus:normError)!==0n||rs.length!==cert.orbits.length)throw Error('Unit or seed coverage');
    for(let j=0;j<rs.length;j++){
      orbits++;
      const seed=rs[j],branch=cert.orbits[j];
      const seedError=seed[0]**2n-field.D*seed[1]**2n-field.k**2n;
      if((isCompact?seedError%orbit.modulus:seedError)!==0n)throw Error('Seed norm');
      const initial=baseClasses(twist,unit,seed,branch.base_tests,field);
      if(String(initial)!==String(branch.base_residues))throw Error('Base sieve');
      if(!initial.length){if(branch.lift!==null)throw Error('Unexpected lift');continue}
      if(isCompact)throw Error('The compact sieve requires an empty branch');
      lifted++;tests+=branch.lift.rows.reduce((n,r)=>n+r.primes.length,0);
      for(const k of modularLift(twist,unit,seed,initial,branch.lift,field,indexExponent)){
        let [U,V]=seed;
        for(let step=0;step<k;step++)[U,V]=[P*U+field.D*Q*V,Q*U+P*V];
        record(U);
      }
    }
  }
  const pairs=[...marks].sort((l,r)=>BigInt(l[0])<BigInt(r[0])?-1:1);
  if(pairs.map(p=>p[0]).join(',')!==expected.join(','))throw Error('Final solutions');
  return {twists:classes.length,splits,orbits,lifted,tests,solutions:pairs};
}
