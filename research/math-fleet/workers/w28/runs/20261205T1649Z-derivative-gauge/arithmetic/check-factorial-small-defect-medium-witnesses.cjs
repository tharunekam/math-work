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
const c={constructed_terminals:0,last_pair_defects_below_one:0,unordered_witness_sets:0,ordered_witness_histories:0,positive_offset_identities:0,permutation_totals:0,two_pole_derivative_controls:0,exact_square_shells:0,fixed_rational_counterexamples:0};
for(const P of [257,1009,4001,16001])for(const narrow of [false,true])for(const a of [2n,16n]){
  const r=prev(narrow?P-1:Math.floor(3*P/5)), p=P;
  const witness=firstPrimes(Math.ceil(P**0.78),P===257?4:5);
  assert(witness.at(-1)<r && prime(p));
  const A=[3,5,...witness], terminal=[...A,r,p], T=a*BigInt(P)**3n;
  const x=new Q(prod(terminal.map(s=>s-1)),prod(terminal)).sub(new Q(1n,T));
  const root=period(A,x),term=period(terminal,x), y=r+p-1;
  const delta=term.e.div(root.e);
  assert(delta.eq(rat(r*p).sub(root.q.mul(y))));
  assert(delta.sign()>0 && delta.sub(1).sign()<0);
  c.constructed_terminals++;c.last_pair_defects_below_one++;
  assert(rat(y).mul(rat(r+p+1).sub(root.q.mul(4))).eq(rat((p-r)**2-1).plus(delta.mul(4))));
  c.exact_square_shells++;
  for(let mask=0;mask<2**witness.length;mask++){
    const selected=witness.filter((_,i)=>mask&(1<<i));
    if(selected.length>4)continue;
    const base=A.filter(s=>!selected.includes(s));
    const parent=period(base,x);
    c.unordered_witness_sets++;
    let fact=1,histories=0;for(let i=1;i<=selected.length;i++)fact*=i;
    for(const order of perms(selected)){
      let current=[...base],data=parent,product=rat(1);
      for(const s of order){
        const u=rat(s).sub(data.q);
        current.push(s);const next=period(current,x);
        assert(u.sign()>0 && u.eq(rat(s*(s-1)).div(next.q.plus(s-1))));
        assert(next.e.eq(data.e.mul(u)));
        product=product.mul(u);data=next;c.positive_offset_identities++;
      }
      assert(product.eq(root.e.div(parent.e)));
      c.ordered_witness_histories++;histories++;
    }
    assert.equal(histories,fact);c.permutation_totals++;
    if(selected.length===1){
      const s=selected[0],q=parent.q,H=rat(r*p).sub(q.mul(y)),hp=rat(r+p).sub(q.mul(2));
      const linear=H.mul(2).sub(hp.mul(y)),second=H.mul(-2*y).sub(linear.mul(hp).mul(2));
      assert(H.sign()>0 && linear.sign()<0 && second.sign()>0);
      const F=q.plus(q.mul(q.sub(1)).mul(y).div(H));
      assert(rat(s).sub(F).eq(rat(s*(s-1)).div(x.mul(T).plus(s))));
      c.two_pole_derivative_controls++;
    }
  }
}
const x=rat(3).div(4),A=[5,29,37],r=617,p=2347;
assert(prime(r)&&prime(p)&&37**2<p && (p-1)%r!==0);
const base=period(A,x),terminal=period([...A,r,p],x);
assert(terminal.e.eq(rat(3).div(4)) && terminal.e.div(base.e).eq(rat(1).div(11)));
c.fixed_rational_counterexamples++;
console.log(JSON.stringify(c,null,2));
