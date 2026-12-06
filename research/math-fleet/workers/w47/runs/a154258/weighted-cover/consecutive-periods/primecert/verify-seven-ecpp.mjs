import {readFileSync} from 'node:fs';

function modpow(a,k,n) {
  let x=1n;
  for(a%=n;k;k>>=1n,a=a*a%n) if(k&1n) x=x*a%n;
  return x;
}
function gcd(a,b) {
  a=a<0n?-a:a; b=b<0n?-b:b;
  while(b) [a,b]=[b,a%b];
  return a;
}

function requireFact(test, message) {
  if (!test) throw Error(message);
}

function basePrime(n, table) {
  requireFact(n>=2n, 'base too small');
  if (n<20000n) {
    for(let q=2n;q*q<=n;q++) requireFact(n%q!==0n, 'composite trial base');
    return;
  }
  const rows=table[n.toString()];
  requireFact(Array.isArray(rows) && rows.length>0,'missing Lucas node');
  let product=1n;
  const factors=new Set();
  for(const [prime, exponent, witness] of rows) {
    const q=BigInt(prime), a=BigInt(witness);
    requireFact(q>=2n && q<n && Number.isSafeInteger(exponent) && exponent>=1 && !factors.has(q),'invalid Lucas factor');
    factors.add(q);
    basePrime(q,table);
    product*=q**BigInt(exponent);
    requireFact((n-1n)%q===0n && modpow(a,n-1n,n)===1n && gcd(modpow(a,(n-1n)/q,n)-1n,n)===1n,'bad Lucas order');
  }
  requireFact(product===n-1n,'incomplete Lucas factorization');
}

function curveArithmetic(n, a, b) {
  const mod=x=>((x%n)+n)%n;
  function inverse(x) {
    let r=n,s=mod(x),u=0n,v=1n;
    while(s) {
      const q=r/s;
      [r,s]=[s,r-q*s];
      [u,v]=[v,u-q*v];
    }
    requireFact(r===1n,'nonunit elliptic denominator');
    return mod(u);
  }
  function add(P,Q) {
    if(P===null) return Q;
    if(Q===null) return P;
    const [x,y]=P,[z,w]=Q;
    if(x===z && mod(y+w)===0n) return null;
    let slope;
    if(x===z) {
      requireFact(y===w,'ambiguous equal abscissas modulo the candidate');
      slope=mod((3n*x*x+a)*inverse(2n*y));
    } else slope=mod((w-y)*inverse(z-x));
    const h=mod(slope*slope-x-z), k=mod(slope*(x-h)-y);
    requireFact(mod(k*k-h*h*h-a*h-b)===0n,'addition left the curve');
    return [h,k];
  }
  function multiply(k,P) {
    let sum=null;
    while(k) {
      if(k&1n) sum=add(sum,P);
      k>>=1n;
      if(k) P=add(P,P);
    }
    return sum;
  }
  return {mod,multiply};
}

function ceilingFourthRoot(n) {
  let low=0n,high=1n;
  while(high**4n<n) high*=2n;
  while(high-low>1n) {
    const middle=(low+high)/2n;
    if(middle**4n>=n) high=middle;
    else low=middle;
  }
  return high;
}

function certify(root,certificate,table) {
  requireFact(Array.isArray(certificate)&&certificate.length>0,'empty chain');
  let target=BigInt(root);
  for(const row of certificate) {
    requireFact(row.length===5 && row[4].length===2,'malformed row');
    const [n,t,s,a]=row.slice(0,4).map(BigInt);
    const [x,y]=row[4].map(BigInt);
    requireFact(n===target && n>3n && n%2n!==0n && t*t<4n*n && s>0n,'candidate or trace mismatch');
    const m=n+1n-t;
    requireFact(m%s===0n,'incomplete elliptic order factor');
    const q=m/s;
    requireFact(q<n && q>(ceilingFourthRoot(n)+1n)**2n,'Hasse threshold');
    const b=y*y-x*x*x-a*x;
    requireFact(gcd(4n*a**3n+27n*b*b,n)===1n,'singular reduction');
    const {mod,multiply}=curveArithmetic(n,a,b);
    const P=[mod(x),mod(y)];
    const sP=multiply(s,P);
    requireFact(sP!==null && multiply(q,sP)===null,'incorrect elliptic order');
    target=q;
  }
  basePrime(target,table);
  return {root,curveRows:certificate.length,LucasBase:String(target)};
}

const expected=[
  '7197108309638972949020920202934083308037422199',
  '236738594118002062985369671622202815290141553094185076152490989341'
];
const table=JSON.parse(readFileSync(new URL('seven-ecpp-lucas-bases.json',import.meta.url),'utf8'));
const result=expected.map((n,i)=>{
  const raw=readFileSync(new URL('seven-cofactor-'+i+'.gp',import.meta.url),'utf8');
  requireFact(/^[\s\d,\[\]-]+$/.test(raw),'invalid certificate token');
  return certify(n,JSON.parse(raw.replace(/-?\d+/g,'"$&"')),table);
});
console.log(JSON.stringify(result));
