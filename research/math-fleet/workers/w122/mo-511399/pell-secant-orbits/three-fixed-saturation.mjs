import { readFileSync } from 'node:fs';

const proof = JSON.parse(readFileSync(new URL('./three-fixed-saturation-certificate.json',import.meta.url),'utf8'));
const initialModulus = 720720;
const mod = (x,p) => (x%p+p)%p;
function prime(p) {
  if (!Number.isSafeInteger(p) || p < 2 || p > 240000) return false;
  for (let k=2;k*k<=p;k++) if (p%k===0) return false;
  return true;
}
function matrixProduct(A,B,p) {
  return [
    mod(A[0]*B[0]+A[1]*B[2],p), mod(A[0]*B[1]+A[1]*B[3],p),
    mod(A[2]*B[0]+A[3]*B[2],p), mod(A[2]*B[1]+A[3]*B[3],p)
  ];
}
function jump(M,p) {
  let R=[1,0,0,1],B=[0,1,p-1,10%p];
  while (M) {
    if (M%2n) R=matrixProduct(R,B,p);
    M/=2n;
    B=matrixProduct(B,B,p);
  }
  return R;
}
const squareTables=new Map;
function admissible(p,kind) {
  if (!prime(p) || p<5) throw Error('test modulus');
  let squares=squareTables.get(p);
  if (!squares) {
    squares=new Uint8Array(p);
    for (let k=0;k<p;k++) squares[k*k%p]=1;
    squareTables.set(p,squares);
  }
  return z=>{
    const f=kind==='b'?12*(z+1):kind==='c'?54*(z*z-4*z-23):3*(2*z+5);
    return squares[mod(f,p)];
  };
}
function tracePeriod(p) {
  let z=11%p,t=103%p;
  const array=[];
  do {
    array.push(z);
    [z,t]=[t,mod(10*t-z,p)];
    if (array.length>initialModulus) throw Error('period bound');
  } while (z!==11%p || t!==103%p);
  if (initialModulus%array.length) throw Error('initial period');
  return array;
}
function check(kind) {
  const {initial,lifts,modulus}=proof[kind];
  const z36=tracePeriod(36);
  let survivors=[];
  for (let i=0;i<initialModulus;i++) if (z36[i%z36.length]===11) survivors.push(i);
  for (const p of initial) {
    const t=tracePeriod(p),allowed=admissible(p,kind),valid=t.map(allowed);
    survivors=survivors.filter(i=>valid[i%t.length]);
  }
  if (survivors.length!==1 || survivors[0]!==0) throw Error('base');
  let M=BigInt(initialModulus),tests=initial.length;
  for (const {q,tests:ps} of lifts) {
    if (!prime(q) || M%BigInt(q)===0n) throw Error('lift index');
    let live=Array.from({length:q},(_,i)=>i);
    for (const p of ps) {
      const R=jump(M,p),allowed=admissible(p,kind),rows=[];
      let z=11%p,t=103%p;
      for (let j=0;j<q;j++) {
        rows.push(allowed(z));
        [z,t]=[mod(R[0]*z+R[1]*t,p),mod(R[2]*z+R[3]*t,p)];
      }
      if (z!==11%p || t!==103%p) throw Error('lift period');
      live=live.filter(j=>rows[j]);
    }
    if (live.length!==1 || live[0]!==0) throw Error('uneliminated lifted residue');
    M*=BigInt(q);
    tests+=ps.length;
  }
  if (M.toString()!==modulus || M<=10n**105n) throw Error('final index bound');
  return {kind,indexModulus:String(M),initialPrimes:initial.length,lifts:lifts.length,tests};
}
function shortModel(Q,R,S) {
  const A=81n*R-27n*Q*Q, B=729n*S-243n*Q*R+54n*Q**3n;
  const D=-4n*A**3n-27n*B*B;
  if (!D || (D<0n?-D:D)>=10n**20n || (A<0n?-A:A)>=3000000n) throw Error('height constants');
  return [A,B,D].map(String);
}
function linearModel(k,h) {
  const l=54n*k;
  return shortModel(54n*h+33n*k,(33n*h+4n*k)*l,4n*h*l*l);
}
const models={b:linearModel(3n,1n),c:shortModel(6n,-18n,0n),v:linearModel(24n,9n)};
console.log(JSON.stringify({models,sequences:['b','c','v'].map(check)}));
