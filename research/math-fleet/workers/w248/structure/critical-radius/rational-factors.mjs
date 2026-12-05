function isprime(n){if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true;}
function positiveDivisors(n){let z=[];for(let i=1;i*i<=n;i++)if(n%i===0){z.push(i);if(i*i!==n)z.push(n/i);}return z.sort((a,b)=>a-b);}
function prepGrowth(row){let [n,...g]=row,kFactors=[];let h=g.map(BigInt);for(let k of positiveDivisors(g.at(-1))){let u=BigInt(k);for(;;){if(h.length<=1)break;let q=[h[0]];for(let i=1;i<h.length-1;i++)q.push(h[i]-u*q[i-1]);if(h.at(-1)!==u*q.at(-1))break;h=q;kFactors.push(k);}}if(h.some(x=>x>=9007199254740991n||x<=-9007199254740991n))throw Error('unsafe residual coefficient');return {n,kFactors,rest:h.map(Number)};}
function finitePrimeTest(poly,p){
  const mod=x=>(x%p+p)%p;let f=poly.map(mod),d=f.length-1;
  if(!f[d]||d<2)return d===1&&f[d]!==0;
  for(let x=0;x<p;x++){let y=0;for(let i=d;i>=0;i--)y=(y*x+f[i])%p;if(y===0)return false;}
  function inv(x){let a=x,b=p,u=1,v=0;while(b){let k=Math.floor(a/b);[a,b]=[b,a-k*b];[u,v]=[v,u-k*v];}return mod(u);}
  let il=inv(f[d]);f=f.map(x=>x*il%p);
  function tr(a){while(a.length&&a.at(-1)===0)a.pop();return a;}
  function mul(a,b){let c=Array(a.length+b.length-1).fill(0);
    for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
    for(let i=c.length-1;i>=d;i--){let z=mod(c[i]);if(z)for(let j=0;j<d;j++)c[i-d+j]-=z*f[j];}
    return tr(c.slice(0,d).map(mod));}
  function gcd(a,b){while(b.length){let il=inv(b.at(-1));while(a.length>=b.length){let w=a.length-b.length,t=a.at(-1)*il%p;
      for(let i=0;i<b.length;i++)a[i+w]=mod(a[i+w]-t*b[i]);tr(a);}
      [a,b]=[b,a];}return a;}
  function pow(a,k){let b=[1];while(k){if(k%2)b=mul(b,a);k=Math.floor(k/2);if(k)a=mul(a,a);}return b;}
  const x=[0,1],gen=pow(x,p),basis=[[1],gen];for(let i=2;i<d;i++)basis.push(mul(basis.at(-1),gen));
  function frob(w){let a=Array(d).fill(0);for(let i=0;i<w.length;i++)if(w[i])for(let j=0;j<basis[i].length;j++)a[j]+=w[i]*basis[i][j];return tr(a.map(mod));}
  let w=gen;let tests=new Set([2,3,4]);for(let q=2;q<=d;q++)if(d%q===0&&isprime(q))tests.add(d/q);
  for(let i=1;i<=d;i++){
    if(i<d&&tests.has(i)){let v=w.slice();while(v.length<2)v.push(0);v[1]=mod(v[1]-1);if(gcd(f.slice(),tr(v)).length!==1)return false;}
    if(i===d)return w.length===2&&w[0]===0&&w[1]===1;
    w=frob(w);
  }throw Error('degree');
}
import {readFileSync} from 'node:fs';
import {deepStrictEqual as eq} from 'node:assert';
const read=rel=>readFileSync(new URL(rel,import.meta.url),'utf8').trim().split('\n').slice(1).map(row=>row.split(',').map(Number));
const data=read('../../enumeration/signed-sphere-polynomials-2-1024.csv'),cert=read('./rational-factors-2-1024.csv');
eq(data.length,1023);eq(data.length,cert.length);
for(const [i,row] of data.entries()){
  const {n,kFactors,rest}=prepGrowth(row),[m,d,c,e,s,t,p]=cert[i];
  eq(n,i+2);eq([m,d,c],[n,row.length-2,row.at(-1)]);eq(kFactors,[...Array(e).fill(1),...Array(s).fill(2)]);
  eq(t,rest.length-1);
  if(!isprime(p)||rest.at(-1)%p===0||!finitePrimeTest(rest,p))throw Error('invalid finite-field irreducibility witness at '+n);
}
console.log('All 1023 complete rational factorizations verified.');
