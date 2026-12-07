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
const counts={finite_subset_drift:0,true_time_factors:0,ordered_stripping_checks:0,real_endpoint_jacobians:0,synthetic_signed_moment_recoveries:0,positive_height_slices:0};
function select(values,k){if(k===0)return [[]];if(values.length<k)return [];const [p,...rest]=values;return select(rest,k).concat(select(rest,k-1).map(a=>[p,...a]));}
function first(n){while(!prime(n))n++;return n;}
for(const pp of [101n,103n,107n,109n])for(const real of [false,true]){
 const original=[3,5,7],A=prod(original),ra=rat(prod(original.map(l=>l-1))).div(A),p=real?new Q(2n*pp+1n,2):rat(pp),R=ra.mul(p.sub(1)).div(p);
 const time=10007n,x=R.sub(rat(1).div(time)),n=rat(A).mul(p),s=rat(1).div(ra.sub(x)),qm=R.mul(time),qa=ra.mul(s);
 assert(p.eq(qa.mul(time).div(rat(time).sub(s))));
 // The last-candidate model has t/p * |dp/dt| = s/(t-s).
 const jac=qa.mul(s).div(rat(time).sub(s).mul(rat(time).sub(s)));
 assert(rat(time).mul(jac).div(p).eq(s.div(rat(time).sub(s))));counts.real_endpoint_jacobians++;
 const primes=[first(1000003),first(1000200),first(1000600),first(1000900),first(1001300)];
 for(const k of [1,2,3])for(const d of select(primes,k)){
  const dd=prod(d),ratio=rat(prod(d.map(l=>l-1))).div(dd),T=rat(1).div(R.mul(ratio).sub(x));
  assert(T.eq(rat(time).div(rat(1).sub(qm.mul(rat(1).sub(ratio))))));
  assert(T.sub(time).sign()>0 && T.sub(2n*time).sign()<0);counts.true_time_factors++;
  let running=rat(1);for(const l of d){running=running.mul(new Q(l-1,l));const ti=rat(1).div(R.mul(running).sub(x));assert(ti.sub(l).sign()<0);counts.ordered_stripping_checks++;}
 }
}
for(const pool of [[3,5,7],[11,13,17,19],[5,7,11,13,17]])for(const k of [1,2,3]){
 const subs=select(pool,k);let M=rat(0),drift=rat(0);
 for(const a of subs){const w=rat(1).div(prod(a)),z=a.reduce((n,p)=>n+(p%7+1),0);M=M.plus(w);drift=drift.plus(w.mul(z));}
 const mean=drift.div(M),heightAtoms=[[1,-5],[7,1]],L0=rat(-4),LU=rat(1);
 let raw=rat(0),corrected=rat(0),slice=rat(0);
 for(const [h,sign] of heightAtoms)for(const a of subs){
  const w=rat(sign).div(prod(a)),z=a.reduce((n,p)=>n+(p%7+1),0),hu=rat(h).plus(new Q(1,4)),u=hu.plus(z);
  raw=raw.plus(w.mul(u));corrected=corrected.plus(w.mul(u).mul(hu.div(hu.plus(mean))));
  if(h>1)slice=slice.plus(w.mul(u));
 }
 assert(raw.eq(M.mul(LU.plus(mean.mul(L0))))&&corrected.eq(M.mul(LU)));counts.synthetic_signed_moment_recoveries+=2;
 assert(slice.sub(corrected).sign()>0);counts.positive_height_slices++;
 for(const h of [0,2,8,100]){
  let direct=rat(0);for(const a of subs){const z=a.reduce((n,p)=>n+(p%7+1),0);direct=direct.plus(rat(h+z).div(prod(a)));}
  assert(direct.eq(M.mul(rat(h).plus(mean))));counts.finite_subset_drift++;
 }
}
console.log(JSON.stringify(counts,null,2));
