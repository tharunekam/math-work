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
const c={preliminary_lifts:0,prime_packets:0,real_last_candidates:0,exact_offset_and_pair_identities:0,unmarked_decodings:0,rank_parity_identities:0,one_band_first_moment_obstructions:0};
function R(ps){return new Q(prod(ps.map(p=>p-1)),prod(ps));}
function first(n){while(!prime(n))n++;return n;}
for(const C of [[3,5],[5,7,11],[3,11,17]])for(const q of [1009,4001,16001,65537]){
 const h=Math.floor(q**0.82),t0=rat(q-h).div(R(C)),x=R(C).sub(rat(1).div(t0)),D=period([...C,q],x),t1=rat(D.m).div(D.e),Q0=period(C,x).q;
 assert(Q0.eq(q-h)&&t1.eq(t0.mul(q).div(rat(q).sub(Q0)))&&Q0.mul(t1).div(t1.sub(t0)).eq(q));
 assert(t1.sub(q).sign()>0&&t1.sub(t0).sign()>0&&x.sign()>0);
 const z=Math.log(Number(t1.n)/Number(t1.d))/Math.log(Number(t0.n)/Number(t0.d)); assert(z>1&&z<1.25);c.preliminary_lifts++;
}
for(const C of [[3,5,7],[3,5,11],[5,11,17]])for(const q0 of [101,107,127])for(const mask of [0,1,2,3])for(const pp of [first(40000),first(44000)])for(const real of [false,true]){
 const qs=[q0,first(1000),first(1250),first(1600)];if(mask&1)qs.push(first(3200));if(mask&2)qs.push(first(5100));
 const r=first(12000),p=real?new Q(2*pp+1,2):rat(pp),B=[...C,...qs],A=[...B,r],m=rat(prod(A)).mul(p);
 const T=rat(BigInt(pp)**4n),x=R(A).mul(p.sub(1)).div(p).sub(rat(1).div(T));
 const ta=rat(1).div(R(A).sub(x)),qa=R(A).mul(ta),ea=rat(prod(A)).div(ta),qb=R(B).div(R(B).sub(x));
 const v=p.sub(qa),u=rat(r).sub(qb),d=u.mul(v),y=p.mul(r).div(p.plus(r-1));
 assert(x.sign()>0&&x.sub(1).sign()<0&&u.sign()>0&&v.sign()>0&&v.sub(1).sign()<0);
 assert(v.eq(p.mul(ta).div(T))&&ea.mul(v).eq(m.div(T))&&m.div(T).sub(1).sign()>0);
 assert(d.eq(p.mul(r).sub(qb.mul(p.plus(r-1))))&&d.eq(p.mul(r).mul(y.sub(1)).div(x.mul(T).plus(y))));
 assert(d.sign()>0&&d.sub(1).sign()<0&&ta.sub(r).sign()>0);c.exact_offset_and_pair_identities++;
 const rest=A.filter(l=>rat(l*l).sub(p).sign()<=0).sort((a,b)=>a-b);
 assert.equal(rest.pop(),q0);assert.equal(prod(rest),prod(C));c.unmarked_decodings++;
 if(real)c.real_last_candidates++;else c.prime_packets++;
}
const laws=[[[2,new Q(1,3)],[5,new Q(2,3)]],[[8,new Q(2,5)],[13,new Q(3,5)]]];
const mean=law=>law.reduce((a,[v,w])=>a.plus(w.mul(v)),rat(0));
for(const y of [0,2,17,101]){
 const mom=[rat(0),rat(0),rat(0)];
 for(const [v0,w0] of [[0,rat(1)],...laws[0].map(([v,w])=>[v,w.mul(-1)])])for(const [v1,w1] of [[0,rat(1)],...laws[1].map(([v,w])=>[v,w.mul(-1)])]){
  const z=rat(y+v0+v1),w=w0.mul(w1);mom[0]=mom[0].plus(w);mom[1]=mom[1].plus(w.mul(z));mom[2]=mom[2].plus(w.mul(z).mul(z));
 }
 assert(mom[0].eq(0)&&mom[1].eq(0)&&mom[2].eq(mean(laws[0]).mul(mean(laws[1])).mul(2)));c.rank_parity_identities+=3;
 let a=rat(y);for(const [v,w] of laws[0])a=a.sub(w.mul(y+v));
 assert(a.eq(mean(laws[0]).mul(-1)));c.one_band_first_moment_obstructions++;
}
console.log(JSON.stringify(c,null,2));
