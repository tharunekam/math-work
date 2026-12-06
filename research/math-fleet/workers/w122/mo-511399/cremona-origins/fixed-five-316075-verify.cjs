'use strict';

function checkedOrbits(D) {
  function root(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const t=(x+n/x)/2n;if(t>=x)return x;x=t}}
  function floor(a,b){let q=a/b;if(a%b!==0n&&(a<0n)!==(b<0n))q--;return q}
  const h=root(D);
  if(h*h===D)throw Error('Square discriminant');
  function stream(z,M,stop) {
    let p=-z,q=M,u0=0n,u1=1n,v0=1n,v1=0n;
    for(;;) {
      const a=floor(p+h+(q<0n?1n:0n),q);
      [u0,u1]=[u1,a*u1+u0];[v0,v1]=[v1,a*v1+v0];
      if(stop(u1,v1))return;
      p=a*q-p;
      if((D-p*p)%q!==0n)throw Error('Invalid complete quotient');
      q=(D-p*p)/q;
    }
  }
  let P,Q;
  stream(0n,1n,(u,v)=>{if(v>0n&&u*u-D*v*v===1n){P=u;Q=v;return true}return false});
  const answer=new Map([['5',['5','0']]]);
  for(const g of [1n,5n]) {
    const M=25n/(g*g);
    for(let z=0n;z<M;z++) {
      if((z*z-D)%M!==0n)continue;
      stream(z,M,(p,q)=>{
        if(q>5n*P)return true;
        const u=g*(M*p+z*q),v=g*q;
        if(u>0n && u<5n*P && v>0n && u*u-D*v*v===25n)answer.set(String(u),[String(u),String(v)]);
        return false;
      });
    }
  }
  return {P:String(P),Q:String(Q),seeds:[...answer.values()].sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1)};
}

function prime(n) {
  if (!Number.isInteger(n) || n<2) return false;
  for(let d=2;d*d<=n;d++) if(n%d===0) return false;
  return true;
}

function localClasses() {
  function divisors(primes) {
    let list=[1];
    for (const p of primes) list=list.concat(list.map(n=>p*n));
    return list;
  }
  function gcd(a,b) {while(b)[a,b]=[b,a%b];return a}
  const c=316075;
  const f1=[2,3,11,4789], f2=[2,7,17,83];
  if (![...f1,...f2,5].every(prime) || 2*3*11*4789!==c-1 || 32*7*17*83!==c-11) throw Error('Invalid factorization');
  const third=new Set(divisors([...new Set([...f1,...f2])]));
  let classes=[];
  for (const a of divisors([2,3,5,11,4789])) for(const b of divisors([2,5,7,17,83])) {
    const g=gcd(a,b),d=(a/g)*(b/g);
    if(third.has(d))classes.push([a,b,d]);
  }
  for (const m of [64,81,125,49]) classes=classes.filter(t=>{
    const tables=twistTables(t,m);
    for(let x=0;x<m;x++) if(tables[0][(x+1)%m]&&tables[1][(11*x+1)%m]&&tables[2][(316075*x+1)%m]) return true;
    return false;
  });
  return classes;
}

function twistTables(t,m) {
  return t.map(d=>{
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

function baseClasses(t,unit,seed,moduli) {
  const L=720720,allowed=new Uint8Array(L).fill(1);
  for(const m of moduli){
    if(!Number.isInteger(m)||m<2||m>2500)throw Error('Invalid initial modulus');
    const n=m%11===0?11*m:m,D=11*t[2]%n,tables=twistTables(t,m),good=new Uint8Array(n);
    for(let x=0;x<m;x++){
      if(tables[0][(x+1)%m]&&tables[1][(11*x+1)%m]&&tables[2][(316075*x+1)%m]) good[(11*x+6)%n]=1;
    }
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

function modularLift(t,unit,seed,initial,cert) {
  const signed=initial.map(x=>x>360360?x-720720:x);
  if(signed.some(k=>Math.abs(k)>1)||String(signed)!==String(cert.refs))throw Error('Unexpected initial classes');
  let M=720720n;
  for(const {q,primes} of cert.rows){
    if(!prime(q)||q>4000)throw Error('Invalid index prime');
    const allowed=signed.map(()=>new Uint8Array(q).fill(1));
    for(const p of primes){
      if(p>200000||p<=11||!prime(p))throw Error('Invalid test prime');
      const D=11*t[2]%p,start=pairMod(seed,p),u=pairMod(unit,p),step=pow(u,M,D,p);
      const good=new Uint8Array(p),tables=twistTables(t,p);
      for(let x=0;x<p;x++)if(tables[0][(x+1)%p]&&tables[1][(11*x+1)%p]&&tables[2][(316075*x+1)%p])good[(11*x+6)%p]=1;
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
  if(M.toString()!==cert.M || M<=10n**145n)throw Error('Insufficient index divisor');
  return signed.filter(k=>k>=0);
}

function intRoot(n){
  if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const next=(x+n/x)/2n;if(next>=x)return x;x=next}
}

function verify(certificates) {
  const classes=localClasses();
  if(classes.length!==14 || certificates.length!==classes.length)throw Error('Expected 14 twist triples');
  const marks=new Map();let orbits=0,lifted=0;
  for(let i=0;i<classes.length;i++){
    const twist=classes[i],c=certificates[i],D=11n*BigInt(twist[2]);
    if(String(c.twist)!==String(twist))throw Error('Twist order');
    const {P,Q,seeds}=checkedOrbits(D),unit=[P,Q].map(BigInt);
    if(c.orbits.length!==seeds.length)throw Error('Seed coverage');
    for(let j=0;j<seeds.length;j++){
      orbits++;
      const branch=c.orbits[j],seed=seeds[j].map(BigInt);
      const initial=baseClasses(twist,unit,seed,branch.base_tests);
      if(String(initial)!==String(branch.base_residues))throw Error('Initial residue list');
      if(!initial.length){if(branch.lift!==null)throw Error('Empty branch');continue}
      lifted++;
      for(const k of modularLift(twist,unit,seed,initial,branch.lift)){
        const u=k===0?seed[0]:unit[0]*seed[0]+D*unit[1]*seed[1];
        if((u-6n)%11n!==0n)continue;
        const x=(u-6n)/11n;if(x<0n)continue;
        const f=(x+1n)*(11n*x+1n)*(316075n*x+1n),y=intRoot(f);
        if(y*y===f)marks.set(String(x),String(y));
      }
    }
  }
  const pairs=[...marks.entries()].sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);
  if(orbits!==40||lifted!==10||pairs.map(a=>a[0]).join(',')!=='0,3,15,29,28733,237629')throw Error('Unexpected final solutions');
  return {twists:classes.length,orbits,lifted,solutions:pairs};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(require('./fixed-five-316075.json')),null,2));
