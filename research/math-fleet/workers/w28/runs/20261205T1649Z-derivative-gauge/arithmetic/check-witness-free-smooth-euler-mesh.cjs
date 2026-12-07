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
// Exact cube switches, mesh intervals, and planted true terminal products.
const counts={cubes_by_rank:[],subset_mesh_gaps:0,fine_prime_tuples:0,one_sided_windows:0,planted_true_terminals:0,distinct_rank_deletions:0,phase_derivative_bounds:0};
function pow(x,k){let z=rat(1);for(let j=0;j<k;j++)z=z.mul(x);return z;}
function fact(k){let z=1;for(let j=2;j<=k;j++)z*=j;return z;}
function ratio(a){return new Q(prod(a),prod(a.map(p=>p-1)));}
function allProducts(a){let values=[rat(1)];for(const q of a)values=values.concat(values.map(z=>z.mul(q)));return values.sort((x,y)=>x.sub(y).sign());}
for(const [Z,steps,anchors] of [[100,[2],[101,107,137,149,179,191,197]],[300,[6,16],[331,367,541,571]],[3000,[10,12,18],[5839]]]){
  const k=steps.length,taken=new Set(),switches=[];
  for(const t of anchors){
    const parity=[[],[]];
    for(let mask=0;mask<(1<<k);mask++){
      const included=steps.filter((_,i)=>mask>>i&1),p=included.reduce((z,h)=>z+h,t);
      assert(prime(p)&&p>=Z&&p<=2*Z&&!taken.has(p));taken.add(p);parity[included.length%2].push(p);
    }
    assert.equal(parity[0].length,2**(k-1));assert.equal(parity[1].length,2**(k-1));
    const sw=ratio(parity[0]).div(ratio(parity[1]));assert(sw.sub(1).sign()>0);switches.push(sw);
    const numerator=prod(steps)*BigInt(fact(k)),lower=new Q(numerator,BigInt(2*Z)**BigInt(k+1)),upper=new Q(numerator,BigInt(Z-1)**BigInt(k+1));
    assert(sw.sub(1).div(sw).sub(lower).sign()>=0 && upper.sub(sw.sub(1)).sign()>=0);
  }
  const values=allProducts(switches),max=switches.reduce((x,y)=>x.sub(y).sign()>0?x:y);
  for(let j=1;j<values.length;j++){assert(values[j].div(values[j-1]).sub(max).sign()<=0);counts.subset_mesh_gaps++;}
  counts.cubes_by_rank.push(anchors.length);
}
const Z=100,bins=[[100,134],[134,167],[167,200]].map(([a,b])=>Array.from({length:b-a},(_,i)=>a+i).filter(prime));
const entries=[];for(const a of bins[0])for(const b of bins[1])for(const c of bins[2])entries.push({ps:[a,b,c],q:ratio([a,b,c]),weight:new Q(1n,prod([a,b,c]))});
entries.sort((a,b)=>a.q.sub(b.q).sign());counts.fine_prime_tuples=entries.length;
for(let i=0;i<entries.length;i+=13){
  const lo=entries[i].q,hi=lo.mul(new Q(100003n,100000n));
  const hit=entries.filter(z=>z.q.sub(lo).sign()>=0 && z.q.sub(hi).sign()<=0);
  const w=hit.reduce((t,z)=>t.plus(z.weight),rat(0));
  assert(hit.length>0 && w.sub(new Q(BigInt(hit.length),BigInt(2*Z)**3n)).sign()>=0 && w.sub(new Q(BigInt(hit.length),BigInt(Z)**3n)).sign()<=0);
  const inverseHit=entries.filter(z=>rat(1).div(z.q).sub(rat(1).div(hi)).sign()>=0 && rat(1).div(z.q).sub(rat(1).div(lo)).sign()<=0);
  assert.equal(inverseHit.length,hit.length);counts.one_sided_windows++;
}
const core=[5,7],r=1009,p=1201,T=BigInt(p)**4n,seen=new Set();
for(let i=0;i<entries.length;i+=4){
  const fine=entries[i].ps,B=[...core,...fine],full=[...B,r,p];
  const x=rat(1).div(ratio(full)).sub(new Q(1n,T)),C=period(core,x),A=period(B,x),m=period(full,x);
  const t=rat(C.m).div(C.e),d=m.e.div(A.e),yy=rat(r*p).div(r+p-1);
  assert(t.sub(7).sign()>0 && t.sub(Z).sign()<0 && x.sign()>0 && x.sub(1).sign()<0);
  assert(rat(m.m).div(m.e).eq(T) && d.eq(rat(r*p).sub(A.q.mul(r+p-1))));
  assert(d.eq(yy.sub(1).mul(r*p).div(x.mul(T).plus(yy))) && d.sign()>0 && d.sub(1).sign()<0);
  const recovered=[...full].sort((a,b)=>a-b).slice(0,-(fine.length+2));
  assert.equal(prod(recovered),prod(core));assert(!seen.has(m.m.toString()));seen.add(m.m.toString());
  counts.planted_true_terminals++;counts.distinct_rank_deletions++;
}
for(const u of [61,92,151])for(const n1 of [31,37])for(const n2 of [43,53])for(let k=2;k<=8;k++){
  const exact=rat(fact(k-1)*Z).mul(rat(1).div(pow(rat(u).sub(rat(1).div(n1)),k)).sub(rat(1).div(pow(rat(u).sub(rat(1).div(n2)),k))));
  const first=rat(fact(k)*Z).mul(rat(1).div(n1).sub(rat(1).div(n2))).div(pow(u,k+1));
  assert(exact.sub(first).sign()>0 && first.mul(2).sub(exact).sign()>0);counts.phase_derivative_bounds++;
}
// A fixed rational centre for the finite-rank deletion/time-window charge.
const seed=entries[Math.floor(entries.length/2)].ps,seedTop=[1009,1201],target=rat(1).div(ratio([...core,...seed,...seedTop])).sub(new Q(1n,1201n**4n));
counts.fixed_centre_shell_classifications=0;counts.fixed_centre_polynomial_horizon_hits=0;
for(const topR of [1009,1031])for(const topP of [1201,1213]){
  assert(prime(topR)&&prime(topP));
  const parentEuler=rat(1).div(ratio([...core,topR,topP]));
  for(const entry of entries){
    const R=parentEuler.div(entry.q),distance=R.sub(target),admitted=distance.sign()>0?rat(1).div(distance):null;
    let hits=0;
    for(let k=16;k<=45;k++){
      const U=2n**BigInt(k),lo=target.plus(new Q(1n,2n*U)),hi=target.plus(new Q(1n,U));
      const fromTime=admitted!==null && admitted.sub(U).sign()>=0 && admitted.sub(2n*U).sign()<0;
      const fromLoss=entry.q.sub(parentEuler.div(hi)).sign()>=0 && entry.q.sub(parentEuler.div(lo)).sign()<0;
      assert.equal(fromTime,fromLoss);counts.fixed_centre_shell_classifications++;
      if(fromTime)hits++;
    }
    assert(hits<=1);
    if(admitted!==null && admitted.sub(BigInt(topP)**2n).sign()>=0 && admitted.sub(BigInt(topP)**5n).sign()<=0 && hits>0)counts.fixed_centre_polynomial_horizon_hits++;
  }
}
assert(counts.fixed_centre_polynomial_horizon_hits>0);
console.log(JSON.stringify(counts,null,2));
