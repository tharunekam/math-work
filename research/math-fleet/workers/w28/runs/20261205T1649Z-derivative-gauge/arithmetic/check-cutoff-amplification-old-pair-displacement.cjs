// Run with node. Every rational or integer identity is checked exactly.
"use strict";
const assert = require("node:assert/strict");
function gcd(a,b) { a=a<0n?-a:a; b=b<0n?-b:b; while(b){const t=a%b; a=b;b=t;} return a; }
class Q {
  constructor(n,d=1n){ n=BigInt(n);d=BigInt(d); assert(d!==0n); if(d<0n){n=-n;d=-d;} const g=gcd(n,d); this.n=n/g;this.d=d/g; }
  plus(b){b=rat(b);return new Q(this.n*b.d+this.d*b.n,this.d*b.d);}
  sub(b){b=rat(b);return new Q(this.n*b.d-this.d*b.n,this.d*b.d);}
  mul(b){b=rat(b);return new Q(this.n*b.n,this.d*b.d);}
  div(b){b=rat(b);return new Q(this.n*b.d,this.d*b.n);}
  sign(){return this.n<0n?-1:this.n>0n?1:0;}
  eq(b){return this.sub(b).sign()===0;}
}
function rat(x){return x instanceof Q?x:new Q(x);}
function prime(n){if(n<2)return false;for(let a=2;a*a<=n;a++)if(n%a===0)return false;return true;}
function prev(n){while(!prime(n))--n;return n;}
function firstPrimes(n,k){const a=[];for(;a.length<k;n++)if(prime(n))a.push(n);return a;}
function prod(a){return a.reduce((z,n)=>z*BigInt(n),1n);}
function period(ps,x){const m=prod(ps), phi=prod(ps.map(p=>p-1)); const e=rat(phi).sub(x.mul(m)); return {m,phi,e,q:rat(phi).div(e)};}
function perms(a){if(a.length===0)return [[]];return a.flatMap((v,i)=>perms(a.filter((_,j)=>j!==i)).map(rest=>[v,...rest]));}
const cnt={positivity_threshold_checks:0,first_new_eligible_cores:0,first_stripped_labels:0,old_pair_ratio_identities:0,second_prime_stripping_histories:0,cutoff_horizon_samples:[]};
function sieve(n){const a=new Uint8Array(n+1);a.fill(1,2);for(let i=2;i*i<=n;i++)if(a[i])for(let j=i*i;j<=n;j+=i)a[j]=0;const out=[];for(let i=2;i<=n;i++)if(a[i])out.push(i);return out;}
const B=[5,7],r=17,p=19,n=[...B,r],m=[...n,p],M=prod(m),Rm=new Q(prod(m.map(k=>k-1)),M);
const num=q=>Number(q.n)/Number(q.d);
for(const t of [1009,10007,100003]){
 const x=Rm.sub(new Q(1n,BigInt(t))),par=period(n,x),term=period(m,x),base=period(B,x),v=rat(p).sub(par.q),delta=term.e.div(base.e),qm=term.q;
 const primes=sieve(16*t),taus=[1.05,1.25,1.6,2],sample=taus.map(()=>0),xf=num(x),qf=num(qm),qaf=num(par.q),zt=Math.log(t);
 for(const l of primes){
  if(m.includes(l))continue;
  if(l<=2*p||Math.abs(l-qf)<10||Math.abs(l-qf-t)<10||(l>t&&l%577===1)){
   const e=period([...m,l],x);assert.equal(e.e.sign()>0,rat(l).sub(qm).sign()>0);cnt.positivity_threshold_checks++;
   if(e.e.sign()>0){
    const tp=rat(e.m).div(e.e),eligible=tp.sub(l).sign()>=0;assert.equal(eligible,rat(l).sub(qm.plus(t)).sign()<=0);
    if(eligible)cnt.first_new_eligible_cores++;else cnt.first_stripped_labels++;
    const a=period([...n,l],x),b=period([...B,l],x),loss=rat(1).div(l);
    assert(rat(p).sub(a.q).div(v).eq(rat(1).sub(qm.mul(loss)).div(rat(1).sub(par.q.mul(loss)))));
    assert(e.e.div(b.e).div(delta).eq(rat(1).sub(qm.mul(loss)).div(rat(1).sub(base.q.mul(loss)))));cnt.old_pair_ratio_identities+=2;
    if(!eligible&&l>2*t&&l<4*t){
     const ll=primes.at(-1),edge2=period([...m,l,ll],x),time2=rat(edge2.m).div(edge2.e),par2=period([...n,l,ll],x);
     const lloss=rat(1).sub(new Q(BigInt(l-1)*BigInt(ll-1),BigInt(l)*BigInt(ll)));
     assert(edge2.e.sign()>0&&time2.sub(ll).sign()<0&&tp.sub(l).sign()<0);
     assert(rat(p).sub(par2.q).div(v).eq(rat(1).sub(qm.mul(lloss)).div(rat(1).sub(par.q.mul(lloss)))));cnt.second_prime_stripping_histories++;
    }
   }
  }
  if(l<=qf+t)continue;
  const f=1/(1-qf/l),weight=f*(zt/Math.log(t*f))**2/l,rel=(qf-qaf)/(l-qaf);
  for(let j=0;j<taus.length;j++)if(f<=taus[j])sample[j]+=zt*weight*rel;
 }
 const values=taus.map((tau,j)=>{const low=Math.max(1+xf,xf*tau/(tau-1)),pred=low>=16?0:Math.log(low/(low-xf))-Math.log(16/(16-xf));assert(sample[j]>=0&&sample[j]<2&&pred>=0&&pred<2);return {horizon_ratio:tau,finite_single_prime_sum:+sample[j].toFixed(7),truncated_limiting_integral:+pred.toFixed(7)};});
 cnt.cutoff_horizon_samples.push({time:t,centre:+xf.toFixed(8),prime_upper_multiple:16,values});
}
console.log(JSON.stringify(cnt,null,2));
