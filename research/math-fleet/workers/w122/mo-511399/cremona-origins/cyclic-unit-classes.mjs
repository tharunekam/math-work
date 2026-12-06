// The square of a certified real-quadratic unit can generate the full possible
// image of the squares of all norm-one units at a finite list of primes.
function factors(n) {
  const out=[];
  for(let q=2; q*q<=n; q++) {
    if(n%q) continue;
    out.push(q);
    while(n%q===0) n/=q;
  }
  if(n>1) out.push(n);
  return out;
}
function gcd(a,b) {while(b) [a,b]=[b,a%b]; return a;}
const lcm=(a,b)=>a/gcd(a,b)*b;
function power(a,n,p) {
  let v=1;
  for(;n;n=Math.floor(n/2),a=a*a%p) if(n%2)v=v*a%p;
  return v;
}
function mul(u,v,d,p) {
  return [(u[0]*v[0]+(d*u[1]%p)*v[1])%p,(u[0]*v[1]+u[1]*v[0])%p];
}
function unitPower(u,e,d,p) {
  if(e<0n) {u=[u[0],(p-u[1])%p]; e=-e;}
  let v=[1,0];
  for(;e;e>>=1n,u=mul(u,u,d,p)) if(e&1n) v=mul(v,u,d,p);
  return v;
}
function root(n) {
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;) {const y=(x+n/x)/2n;if(y>=x)return x;x=y;}
}

function unitResidues(D,steps,tests){
  const modulus=tests.reduce((m,p)=>m*BigInt(p),1n), h=root(D);
  const groups=new Map(), residues=tests.map(()=>[1,0]);
  for(const term of steps) {
    const divisor=term.length===2?1n:BigInt(term[0]);
    if(!groups.has(divisor))groups.set(divisor,new Map());
    groups.get(divisor).set(term[term.length-2],BigInt(term[term.length-1]));
  }
  for(const [divisor,terms] of groups) {
    let pp=0n,qq=divisor,A=1n,B=0n,C=0n,E=1n;
    const last=Math.max(...terms.keys());
    for(let j=1;j<=last;j++) {
      const v=(h+pp)/qq;
      [A,B]=[(A*v+B)%modulus,A];
      [C,E]=[(C*v+E)%modulus,C];
      pp=v*qq-pp;qq=(D-pp*pp)/qq;
      if(!terms.has(j))continue;
      const norm=(j%2?-1n:1n)*divisor*qq;
      for(const [i,p] of tests.entries()) {
        const z=BigInt(p), d=Number(D%z), n=Number((norm%z+z)%z);
        if(!n) throw Error('Test prime divides a selected norm');
        const a=Number(divisor*A%z),c=Number(C%z),inv=power(n,p-2,p);
        const u=[(a*a+(d*c%p)*c)%p*inv%p,(2*a*c%p)*inv%p];
        if((u[0]*u[0]-(d*u[1]%p)*u[1]-1)%p!==0)throw Error('Local unit norm');
        residues[i]=mul(residues[i],unitPower(u,terms.get(j),d,p),d,p);
      }
    }
  }
  return residues;
}

function squareImage(D,tests,residues) {
  let M=1,ambient=1;
  const rows=tests.map((p,i)=>{
    const z=BigInt(p),d=Number(D%z),eta=residues[i],square=mul(eta,eta,d,p);
    const N=p-(power(d,(p-1)/2,p)===1?1:-1);
    if(String(unitPower(square,BigInt(N/2),d,p))!=='1,0')throw Error('Torus size');
    let order=N/2;
    for(const q of factors(order))while(order%q===0 &&
        String(unitPower(square,BigInt(order/q),d,p))==='1,0') order/=q;
    M=lcm(M,order);ambient=lcm(ambient,N/2);
    if(!Number.isSafeInteger(ambient)||ambient>2000000)throw Error('Index enumeration capacity');
    return {p,z,d,eta,square,order};
  });
  if(M!==ambient)throw Error('Unit powers can occupy a larger group');
  return {M,rows};
}

function testPrimes(field,certificate) {
  const {D,k,slope}=field, tests=certificate.tests;
  if(!Array.isArray(tests) || !tests.length || new Set(tests).size!==tests.length ||
      tests.some(p=>!Number.isInteger(p)||p<3||p>100000||factors(p)[0]!==p||
        (2n*D*k*slope)%BigInt(p)===0n)) throw Error('Invalid unit-image primes');
  return tests;
}

export function verifyCyclicUnitClasses(field,twist,certificate,negative) {
  const {D,k,slope,intercept,coefficients}=field, tests=testPrimes(field,certificate);
  const {M,rows}=squareImage(D,tests,unitResidues(D,certificate.steps,tests));
  const live=new Uint8Array(M).fill(1);
  for(const {p,z,d,eta,square,order} of rows) {
    const good=new Uint8Array(order), inv=power(Number(slope%z),p-2,p);
    let v=negative?eta.map(x=>(p-x)%p):eta.slice();
    for(let j=0;j<order;j++){
      const x=(Number(k%z)*v[0]%p-Number(intercept%z)+p)%p*inv%p;
      good[j]=Number(coefficients.every((c,i)=>{
        const value=(Number(c%z)*x+1)%p*Number(twist[i]%z)%p;
        return power(value,(p-1)/2,p)!==p-1;
      }));
      v=mul(v,square,d,p);
    }
    for(let j=0;j<M;j++)if(!good[j%order])live[j]=0;
  }
  if(live.some(Boolean))throw Error('Unit images admit a residue class');
  return M;
}

export function verifySplitDenominatorClasses(field,twist,certificate,m,parity,negative) {
  const {D,k,slope,intercept,coefficients}=field, tests=testPrimes(field,certificate);
  const {M,rows}=squareImage(D,tests,unitResidues(D,certificate.steps,tests));
  const beta=unitResidues(D,certificate.splitDenominator.steps,tests);
  const live=[new Uint8Array(M).fill(1),new Uint8Array(M).fill(1)];
  for (const [i,{p,z,d,eta,square,order}] of rows.entries()) {
    const inv=power(Number(slope%z),p-2,p), allowed=new Uint8Array(p);
    const N=p-(power(d,(p-1)/2,p)===1?1:-1);
    function testImage(u) {
      const x=(Number(k%z)*u[0]%p-Number(intercept%z)+p)%p*inv%p;
      if (coefficients.every((c,i)=>power((Number(c%z)*x+1)%p*Number(twist[i]%z)%p,(p-1)/2,p)!==p-1))
        allowed[unitPower(u,m%BigInt(N),d,p)[0]]=1;
    }
    // Parametrize A²-dB²=1 by the lines through (-1,0).
    testImage([p-1,0]);
    let count=1;
    for(let t=0;t<p;t++) {
      const w=d*t%p*t%p, denom=(1-w+p)%p;
      if(!denom)continue;
      const inverse=power(denom,p-2,p);
      testImage([(1+w)*inverse%p,2*t*inverse%p]);
      count++;
    }
    if(count!==N)throw Error('Incomplete norm-one torus');
    for (let sign=0;sign<2;sign++) {
      let u=beta[i].slice();
      if(sign)u[1]=(p-u[1])%p;
      if(parity)u=mul(u,eta,d,p);
      if(negative)u=u.map(x=>(p-x)%p);
      const good=new Uint8Array(order);
      for(let j=0;j<order;j++){good[j]=allowed[u[0]];u=mul(u,square,d,p);}
      for(let j=0;j<M;j++)if(!good[j%order])live[sign][j]=0;
    }
  }
  if(live.some(v=>v.some(Boolean)))throw Error('A denominator orientation admits a common exponent');
  return {squareImageOrder:M,denominatorValuation:String(m)};
}
