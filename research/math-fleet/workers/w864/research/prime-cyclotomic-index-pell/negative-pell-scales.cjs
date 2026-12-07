'use strict';

function isqrt(n) {
  if(n<2n)return n;
  let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const y=(a+n/a)/2n;if(y>=a)return a;a=y;}
}
function primeFactors(n) {
  const a=[];for(let p=2n;p*p<=n;p+=(p===2n?1n:2n)){
    if(n%p===0n){a.push(p);while(n%p===0n)n/=p;}
  }if(n>1n)a.push(n);return a;
}
function exactDivide(a,b) {
  a=a.slice();const q=Array(Math.max(0,a.length-b.length+1)).fill(0n);
  for(let k=a.length-b.length;k>=0;k--){q[k]=a[k+b.length-1];for(let i=0;i<b.length;i++)a[i+k]-=q[k]*b[i];}
  if(a.some(v=>v!==0n))throw Error('polynomial division');return q;
}
function cyclotomic(n,cache=new Map()) {
  if(cache.has(n))return cache.get(n);
  let x=Array(n+1).fill(0n);x[n]=1n;x[0]=-1n;
  for(let d=1;d<n;d++)if(n%d===0)x=exactDivide(x,cyclotomic(d,cache));
  cache.set(n,x);return x;
}
function evaluate(f,x) {let y=0n;for(let k=f.length-1;k>=0;k--)y=y*x+f[k];return y;}
function powmod(a,e,m){let z=1n;for(;e;e>>=1n){if(e&1n)z=z*a%m;a=a*a%m;}return z;}
function order9(p) {let o=p-1n;for(const d of primeFactors(o))while(o%d===0n&&powmod(9n,o/d,p)===1n)o/=d;return o;}
function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
function makeAux(limit){
 const sp=new Uint32Array(limit+1),out=[];
 for(let j=2;j<=limit;j++)if(!sp[j]){for(let k=j;k<=limit;k+=j)if(!sp[k])sp[k]=j;}
 for(let i=5;i<=limit;i+=2)if(sp[i]===i){let p=BigInt(i),ord=order9(p);
  if(powmod(9n,ord,p*p)!==1n)out.push({p,ord});}
 return out;
}
function v2(t) {let b=0;while(t%2n===0n){t/=2n;b++;}return b;}
function negativeUnit(D) {
  const a0=isqrt(D);if(D===a0*a0)throw Error('square radicand');
  let M=0n,Q=1n,a=a0,p0=0n,p1=1n,q0=1n,q1=0n;
  for(let steps=1;;steps++){
    const x=a*p1+p0,y=a*q1+q0,sign=x*x-D*y*y;
    if(sign===-1n)return {x:String(x),y:String(y),steps};
    if(sign===1n)return null;
    p0=p1;p1=x;q0=q1;q1=y;M=Q*a-M;Q=(D-M*M)/Q;a=(a0+M)/Q;
  }
}
function row(D,primes,aux) {
  const orders=primes.map(p=>order9(p));
  const levels=orders.map(o=>v2(o)-1);
  if(!levels.length||levels[0]<0||levels.some(b=>b!==levels[0]))
    return {D:String(D),status:'incompatible',levels};
  const level=levels[0],bound=(8n*D+2n)*BigInt(D.toString(2).length+2);
  let U=orders.reduce((a,o)=>a/gcd(a,o/2n)*(o/2n),1n);
  const start=String(U),forced=[];let changed=true;
  while(changed&&U<=bound) {
    changed=false;
    for(const {p,ord} of aux) {
      if(v2(ord)!==level+1||U%(ord/2n)!==0n)continue;
      let v=U,e=0;while(v%p===0n){v/=p;e++;}
      if((e+1)%2===Number(D%p===0n))continue;
      U*=p;forced.push(String(p));changed=true;if(U>bound)break;
    }
  }
  const r={D:String(D),level,bound:String(bound),start,forced,U:String(U)};
  if(U>bound)return {...r,status:'bound'};
  if(D>10000000000n)return {...r,status:'open at this single scale'};
  const unit=negativeUnit(D);
  if(!unit)return {...r,status:'negative Pell insoluble'};
  let x=BigInt(unit.x),n=0;while(x%3n===0n){x/=3n;n++;}
  return x===1n&&n>0?{...r,unit,status:'candidate',n}:{...r,unit,status:'unit exclusion'};
}
function family(m,aux) {
  const ps=primeFactors(BigInt(m)),r=ps.reduce((a,b)=>a*b,1n),v=BigInt(m)/r;
  if(v%2n!==0n)throw Error('even substitution required');
  const f=cyclotomic(Number(r)),X=3n**v,C=evaluate(f,X),E=evaluate(f.slice(1).map((a,i)=>BigInt(i+1)*a),X);
  const allowed=[...new Set([...primeFactors(v),...primeFactors(C),...primeFactors(E)])].filter(p=>p%4n===1n);
  let sets=[[]];for(const p of allowed)sets=sets.concat(sets.map(s=>s.concat(p)));
  const rows=[];for(const s of sets){const D=s.reduce((a,p)=>a*p,2n);if(D%24n===10n)rows.push(row(D,s,aux));}
  const possible=rows.filter(w=>w.status==='candidate'||w.status==='open at this single scale');
  const initialLevels=[...new Set(possible.map(w=>w.level))],levels=[],exponents=new Set();
  for(const b of initialLevels) {
    const restrictions=[];
    for(let j=0;j<v2(v);j++){const same=possible.filter(w=>w.level===b+j);
      if(same.every(w=>w.status==='candidate'))restrictions.push({j,ns:same.map(w=>w.n/(2**j)).filter(Number.isInteger)});
    }
    if(!restrictions.length){levels.push({b,status:'open'});continue;}
    const ns=restrictions[0].ns.filter(n=>restrictions.every(t=>t.ns.includes(n)));for(const n of ns)exponents.add(n);
    levels.push({b,status:'bounded',restrictions,ns});
  }
  const phi0=ps.reduce((a,p)=>a*(p-1n),1n),tested=[];
  for(const n of exponents){const q=2*n+1;if(m%q===0||primeFactors(BigInt(q))[0]!==BigInt(q))continue;
    for(let a=1,V=v;V<phi0*BigInt(q-1);a++,V*=BigInt(q)){
      const B=3n**V,c=evaluate(f,B),u=evaluate(f,B**BigInt(q));if(u%c)throw Error('division');
      const t=u/c-1n,k=isqrt(isqrt(t));if(k**4n>t||(k+1n)**4n<=t)throw Error('fourth-root bracket');
      tested.push({q,a,d:String(r*BigInt(q)*V),value:String(t+1n),k:String(k),fits:k**4n===t});
    }
  }
  return {m,r:String(r),v:String(v),C:String(C),E:String(E),allowed:allowed.map(String),rows,levels,tested,
    complete:levels.every(t=>t.status==='bounded')&&tested.every(t=>!t.fits)};
}
function main(bases){const aux=makeAux(3000);return bases.map(m=>family(m,aux));}
module.exports={main};
if(require.main===module){const xs=process.argv.slice(2).map(Number);console.log(JSON.stringify(main(xs.length?xs:[24,40,48,56,72,80,88,96]),null,2));}
