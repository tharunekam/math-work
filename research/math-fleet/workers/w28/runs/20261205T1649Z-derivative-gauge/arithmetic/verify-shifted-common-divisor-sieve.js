"use strict";
// Node 18+, no dependencies. Prints a deterministic replay receipt.
const abs=n=>n<0n?-n:n;
function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
class Q {
  constructor(a,b=1n){a=BigInt(a);b=BigInt(b);const g=gcd(a,b);this.a=a/g;this.b=b/g;if(this.b<0n){this.a=-this.a;this.b=-this.b}}
  plus(q){return new Q(this.a*q.b+q.a*this.b,this.b*q.b)}
  times(q){return new Q(this.a*q.a,this.b*q.b)}
  div(q){return new Q(this.a*q.b,this.b*q.a)}
  le(q){return this.a*q.b<=q.a*this.b}
  eq(q){return this.a===q.a&&this.b===q.b}
}
const q=(a,b=1)=>new Q(a,b);
function assert(ok){if(!ok)throw Error("check failed")}
const primes=[2,3,5,7,11,13,17,19,23,29,31];
const supports=[[2,3,5,7],[3,5,11,13],[3,7,19],[2,5,17]];
const zz=[9,17,23,31];
const intervals=[[100,101],[700,244],[2000,433]];
let probabilityLaws=0,selbergForms=0,sieveBounds=0;
function factor(n){return primes.filter(p=>n%p===0)}
for(const A of supports) {
  let total=q(0);
  for(let mask=0;mask<1<<A.length;mask++){
    const forced=A.filter((p,i)=>mask>>i&1);
    const special=A.filter(p=>!forced.includes(p));
    const d=forced.reduce((v,p)=>v*p,1);
    const mass=A.reduce((v,p)=>v.times(q(forced.includes(p)?1:p-2,p-1)),q(1));
    total=total.plus(mass);
    if(special.includes(2)){assert(mass.eq(q(0)));continue}
    for(const z of zz){
      const rows=[];
      for(let j=1;j<=z;j++){
        const pf=factor(j);
        if(pf.reduce((v,p)=>v*p,1)!==j||pf.some(p=>d%p===0))continue;
        const nu=pf.reduce((v,p)=>v*(special.includes(p)?2:1),1);
        const g=pf.reduce((v,p)=>{const r=special.includes(p)?2:1;return v.times(q(r,p-r))},q(1));
        rows.push({j,pf,a:q(nu,j),g,mu:(pf.length%2?-1:1)})
      }
      const G=rows.reduce((v,r)=>v.plus(r.g),q(0));let form=q(0);
      for(const i of rows){
        const Gd=rows.filter(r=>r.j*i.j<=z&&gcd(BigInt(i.j),BigInt(r.j))===1n).reduce((v,r)=>v.plus(r.g),q(0));
        i.lam=q(i.mu).times(i.g).div(i.a).times(Gd).div(G);assert(q(abs(i.lam.a),i.lam.b).le(q(1)));
      }
      for(const i of rows)for(const j of rows){
        const pf=[...new Set([...i.pf,...j.pf])];
        const a=pf.reduce((v,p)=>v.times(q(special.includes(p)?2:1,p)),q(1));
        form=form.plus(i.lam.times(j.lam).times(a));
      }
      assert(form.eq(q(1).div(G)));selbergForms++;
      for(const [start,W] of intervals){
        let survivors=0,major=q(0);
        for(let m=start;m<start+W;m++){
          const v=1+d*m;
          const bad=p=>v%p===0||special.includes(p)&&v%p===1;
          if(!primes.some(p=>p<=z&&bad(p)))survivors++;
          const s=rows.filter(r=>r.pf.every(bad)).reduce((v,r)=>v.plus(r.lam),q(0));
          major=major.plus(s.times(s));
        }
        assert(q(survivors).le(major));sieveBounds++;
      }
    }
  }
  assert(total.eq(q(1)));probabilityLaws++;
}
assert(q(106,175).eq(q(212,100).times(q(4,7)).div(q(2))));
// Base-2 logarithmic scales with loglog(s)=2^m and log(W)=4^m.
let subpowerScales=0;
for(let m=5n;m<=14n;m++){
  const loglogS=2n**m,logS=2n**loglogS,logW=loglogS**2n;
  assert(logW/loglogS===2n**m);
  assert(logW*loglogS*(2n**m)<logS);
  subpowerScales++;
}
console.log(JSON.stringify({subpowerScales,probabilityLaws,selbergForms,sieveBounds,registeredCutoff:"106/175",result:"pass"}));
