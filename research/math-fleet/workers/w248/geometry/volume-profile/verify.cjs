'use strict';

// Exact rational arithmetic. The denominator may be unreduced at construction.
function gcd(a,b) { a=a<0n?-a:a; b=b<0n?-b:b; while(b) [a,b]=[b,a%b]; return a; }
class Q {
  constructor(a,b=1n) { a=BigInt(a); b=BigInt(b); if(b<=0n) throw Error('denominator'); const g=gcd(a,b); this.a=a/g; this.b=b/g; }
  add(y) { return new Q(this.a*y.b+y.a*this.b,this.b*y.b); }
  neg() { return new Q(-this.a,this.b); }
  sub(y) { return this.add(y.neg()); }
  mul(y) { return new Q(this.a*y.a,this.b*y.b); }
  div(y) { if(y.a<=0n) throw Error('positive divisor required'); return new Q(this.a*y.b,this.b*y.a); }
  lt(y) { return this.a*y.b<y.a*this.b; }
}
const q=(a,b)=>new Q(a,b), zero=q(0),one=q(1);
function check(x) { if(!x) throw Error('certificate check failed'); }
function expLower(x,k) { let sum=one,t=one; for(let j=1;j<=k;j++) { t=t.mul(x).div(q(j)); sum=sum.add(t); } return sum; }
function atanPartial(x,k) { let sum=zero,t=x; for(let j=0;j<k;j++) {sum=sum.add(t.div(q(2*j+1)));t=t.mul(x).mul(x).neg();} return sum; }
const A=q(30151,100000), B=q(33474,100000), L=q(31396,10000), C=q(957,10000), D=q(108,1000);
const rate=x=>C.sub(D.mul(x));
const surface=q(141,800),Vlo=q(314159,300000),Vhi=q(314160,300000),cap=q(1,20);
function surfaceBounds() {
  const at5=k=>atanPartial(q(1,5),k), at239=k=>atanPartial(q(1,239),k);
  check(Vlo.mul(q(3)).lt(q(16).mul(at5(8)).sub(q(4).mul(at239(3)))));
  check(q(16).mul(at5(9)).sub(q(4).mul(at239(4))).lt(Vhi.mul(q(3))));
  check(q(12533,10000).mul(q(12533,10000)).lt(Vlo.mul(q(3,2))));
  check(q(100000,62122).lt(expLower(q(975,2048),7)));
  check(q(2).lt(expLower(q(69315,100000),8)));
  check(surface.lt(q(12533,10000).mul(q(37878,100000)).div(q(269315,100000))));
  check(A.lt(q(2).mul(surface).mul(Vlo.sub(cap)).sub(cap)));
  check(q(2).mul(surface).mul(Vhi.sub(cap)).mul(Vhi.sub(cap)).div(Vlo).lt(B));
  check(q(1600,3).lt(expLower(L.mul(q(2)),30)));
}
function bernstein() {
  for(const m of [0,1]) {
    const term=x=>m?B.mul(q(2)).mul(x).sub(A):zero;
    const f=x=>A.sub(B.mul(x)).sub(L.add(term(x)).mul(rate(x))).sub(q(5).mul(B).mul(x).mul(rate(x)).mul(rate(x)));
    const df=x=>B.neg().sub(q(2*m).mul(B).mul(rate(x))).add(D.mul(L.add(term(x)))).sub(q(5).mul(B).mul(rate(x).mul(rate(x)).sub(q(2).mul(D).mul(x).mul(rate(x)))));
    for(let j=0;j<4;j++) {
      const l=q(j,8),r=q(j+1,8),step=q(1,24);
      for(const z of [f(l),f(l).add(step.mul(df(l))),f(r).sub(step.mul(df(r))),f(r)]) check(zero.lt(z));
    }
  }
}
function growthFactors() {
  const scale=1000000000, F=x=>x.mul(one.add(rate(x)));
  let u=scale/2,prod=one;
  const out=[rate(q(1,2))],upper=[u];
  for(let j=1;j<=34;j++) {
    const prev=q(u,scale);
    let l=0,r=u;
    while(r-l>1) { const m=Math.floor((l+r)/2); if(F(q(m,scale)).lt(prev)) l=m; else r=m; }
    u=r; check(!F(q(u,scale)).lt(prev)); upper.push(u);
    prod=prod.mul(one.add(rate(q(u,scale))));
    out.push(prod.mul(out[0]));
  }
  check(one.lt(out[32].mul(q(606,233))));
  const beta=q(21,34), pack=one.add(beta).add(beta.mul(beta)).add(beta.mul(beta).mul(beta));
  check(one.lt(out[34].mul(pack)));
  const initial=[1,4,11,20,32,52,84,136,220,356,576];
  for(let j=0;j<initial.length;j++) check(q(initial[j]).lt(out[j+21].mul(q(2424))));
  const weights=upper.slice(1).map(k=>1095700n-(108000n*BigInt(k)+999999999n)/1000000000n);
  const prodW=t=>weights.slice(0,t).reduce((a,b)=>a*b,1n);
  check(417n*606n*prodW(32)>10000n*233n*1000000n**32n);
  check(417n*87835n*prodW(34)>10000n*39304n*1000000n**34n);
  return upper;
}
function smallLevels(visitLevels=()=>{}) {
  let max=0;
  for(let n=2;n<=66;n++) {
    const key=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
    const mark=new Uint8Array(n**4),start=key(1,0,0,1); mark[start]=1;
    let layer=[start],depth=-1,count=1; const sizes=[];
    while(layer.length) {
      const next=[]; depth++;sizes.push(layer.length);
      function visit(id) { if(!mark[id]) { mark[id]=1;next.push(id);count++; } }
      for(let id of layer) {
        const d=id%n; id=(id-d)/n; const c=id%n; id=(id-c)/n; const b=id%n;const a=(id-b)/n;
        visit(key((n-b)%n,a,(n-d)%n,c)); visit(key(b,(n-a)%n,d,(n-c)%n));
        visit(key(a,(b+a)%n,c,(d+c)%n)); visit(key(a,(b-a+n)%n,c,(d-c+n)%n));
      }
      layer=next;
    }
    let group=n**3,k=n;
    for(let p=2;p<=k;p++) if(k%p===0) { group=group/(p*p)*(p*p-1); while(k%p===0) k/=p; }
    check(count===group);check(depth<33);max=Math.max(max,depth);visitLevels(n,sizes);
  }
  check(max===31);
}
function integralPrefix() {
  const id=[1,0,0,1],seen=new Set([id.join(',')]);let layer=[id],sizes=[1],height=1;
  for(let j=1;j<=11;j++) {
    const next=[];
    for(const [a,b,c,d] of layer) for(const v of [[-b,a,-d,c],[b,-a,d,-c],[a,b+a,c,d+c],[a,b-a,c,d-c]]) {
      const k=v.join(','); if(seen.has(k)) continue; seen.add(k); next.push(v);
      height=Math.max(height,...v.map(Math.abs));
    }
    sizes.push(next.length); layer=next;
  }
  check(height===33 && seen.size===2424 && sizes.join(',')==='1,4,11,20,32,52,84,136,220,356,576,932');
}
function verify() {surfaceBounds();bernstein();const upper=growthFactors();integralPrefix();smallLevels();return {upper,early:33,late:38,window:70};}
// standalone
if(require.main===module) console.log(JSON.stringify(verify()));

module.exports={q,zero,one,check,expLower,atanPartial,smallLevels,integralPrefix};
