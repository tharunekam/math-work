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
function fundamental(D) {
  const a0=isqrt(D);if(a0*a0===D)throw Error('square Pell radicand');
  let m=0n,den=1n,a=a0,pm=1n,pmm=0n,qm=0n,qmm=1n;
  let steps=0;
  for(;;){const p=a*pm+pmm,q=a*qm+qmm;steps++;
    if(p*p-D*q*q===1n)return {x:p,y:q,steps};
    pmm=pm;pm=p;qmm=qm;qm=q;
    m=den*a-m;den=(D-m*m)/den;a=(a0+m)/den;
  }
}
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
function force(D,ds,aux){
  let U=D%2n?2n:1n;const ords=[];
  for(const p of ds)if(p>2n){const o=order9(p);ords.push([String(p),String(o)]);U=U/gcd(U,o)*o;}
  const bound=(8n*D+2n)*BigInt(D.toString(2).length+2),start=U;
  let steps=[],changed=true;
  while(changed&&U<=bound){
    changed=false;
    for(const {p,ord} of [{p:2n,ord:1n},...aux]){
      if(U%ord!==0n)continue;
      let k=0,v=U;while(v%p===0n){k++;v/=p;}
      if((k+1)%2!==Number(D%p===0n)){U*=p;steps.push(String(p));changed=true;if(U>bound)break;}
    }
  }
  return {D:String(D),orders:ords,initialU:String(start),bound:String(bound),forced:steps,finalU:String(U),excluded:U>bound};
}
function family(m,aux) {
 const F=cyclotomic(m),C=evaluate(F,3n),E=evaluate(F.slice(1).map((a,i)=>BigInt(i+1)*a),3n);
 const support=[...new Set([...primeFactors(C),...primeFactors(E)])].filter(p=>p!==3n);
 let sets=[[]];for(const p of support)sets=sets.concat(sets.map(s=>[...s,p]));
 const cases=[];for(const ds of sets){const D=ds.reduce((a,b)=>a*b,1n);if(D%3n!==2n)continue;cases.push(force(D,ds,aux));}
 return {m,C:String(C),derivative:String(E),support:support.map(String),cases};
}
function completeFamily(m,aux) {
 const r=family(m,aux),F=cyclotomic(m),C=BigInt(r.C);
 for(const t of r.cases)if(!t.excluded) {
   const D=BigInt(t.D);if(D>10000000000n)throw Error('unresolved large Pell radicand '+D);
   const {x,y,steps}=fundamental(D);let v=x,n=0;while(v%3n===0n){v/=3n;n++;}
   t.pell={x:String(x),y:String(y),steps,powerOfThree:v===1n};
   if(v!==1n)continue;
   const q=2*n+1,prime=q>1&&primeFactors(BigInt(q))[0]===BigInt(q);
   Object.assign(t.pell,{q,prime,dividesM:m%q===0});
   if(!prime||m%q===0)continue;
   const num=evaluate(F,3n**BigInt(q));if(num%C!==0n)throw Error('nonintegral cyclotomic quotient');
   const N=num/C,k=isqrt(isqrt(N-1n));if(!(k**4n<N&&(k+1n)**4n>=N))throw Error('fourth root bracket');
   Object.assign(t.pell,{index:m*q,value:String(N),lowerFourthRoot:String(k),fourthPower:N-1n===k**4n});
 }
 return r;
}
function main(){const aux=makeAux(3000),bases=[24,40,48,56,72,80,88,96];
 const families=bases.map(m=>completeFamily(m,aux));
 const cases=families.flatMap(f=>f.cases),left=cases.filter(x=>x.pell?.fourthPower);
 return {bases,auxiliaryPrimeLimit:3000,directedPellCases:cases.length,exponentBoundContradictions:cases.filter(x=>x.excluded).length,
   explicitFundamentals:cases.filter(x=>x.pell).length,fullQuarticValues:cases.filter(x=>x.pell?.value).length,
   candidates:left,families};
}
module.exports={completeFamily,makeAux,main};
if(require.main===module)console.log(JSON.stringify(main(),null,2));