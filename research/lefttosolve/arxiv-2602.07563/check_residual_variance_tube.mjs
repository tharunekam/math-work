// Run with node check_residual_variance_tube.mjs. Arithmetic throughout is rational.
function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}

class Fraction {
  constructor(n, d = 1n) {
    n = BigInt(n);
    d = BigInt(d);
    if (d === 0n) throw Error("zero denominator");
    const scale = gcd(n, d) * (d < 0n ? -1n : 1n);
    this.n = n / scale;
    this.d = d / scale;
  }
  add(b) { return new Fraction(this.n*b.d + b.n*this.d, this.d*b.d); }
  sub(b) { return new Fraction(this.n*b.d - b.n*this.d, this.d*b.d); }
  mul(b) { return new Fraction(this.n*b.n, this.d*b.d); }
  div(b) { return new Fraction(this.n*b.d, this.d*b.n); }
  cmp(b) { return this.n*b.d - b.n*this.d; }
  eq(b) { return this.cmp(b) === 0n; }
}
const Q = (n,d) => new Fraction(n,d);
const zero = Q(0), one = Q(1), two = Q(2);
const constant = v => [v, zero, zero];
const add = (a,b) => a.map((v,i) => v.add(b[i]));
const scale = (a,v) => a.map(t => t.mul(v));
// A jet contains the value and the coefficients of h and h^2, in that order.
function multiply(a,b) {
  return [a[0].mul(b[0]), a[0].mul(b[1]).add(a[1].mul(b[0])),
    a[0].mul(b[2]).add(a[1].mul(b[1])).add(a[2].mul(b[0]))];
}
function divide(a,b) {
  const c = [];
  for (let d=0; d<=2; ++d) {
    let v=a[d];
    for (let j=1; j<=d; ++j) v=v.sub(b[j].mul(c[d-j]));
    c.push(v.div(b[0]));
  }
  return c;
}
// Wästlund's original triangular recurrence (41), with no peeled factors.
function original(m,n,k,x) {
  const z=[x,one,zero];
  let previous=[constant(one)];
  for (let i=1; i<=k; ++i) {
    const row=[], columns=n-k+i;
    for (let j=0; j<i; ++j) {
      const rows=m-j;
      let rhs=scale(previous[j],Q(columns));
      if (j>0) {
        rhs=add(rhs,scale(previous[j-1],Q(rows*columns)));
        rhs=add(rhs,scale(multiply(z,row[j-1]),Q((i-j+1)*rows)));
      }
      const pivot=add(constant(Q(rows*columns)),scale(z,Q(-(i-j))));
      row.push(divide(rhs,pivot));
    }
    row.push(add(previous[i-1],scale(multiply(z,row[i-1]),Q(1,columns))));
    previous=row;
  }
  return previous[k];
}
// Independent evaluation through event probabilities in the physical queue.
// State h counts live labels. The holding up to death or row change is
// exponential with raw mean h/[(n-k+i)(m-i+h)].
function physical(m,n,k,x) {
  let incoming=[constant(one)];
  for (let i=1; i<=k; ++i) {
    const nu=m-i, columns=n-k+i;
    const active=[constant(zero),...incoming];
    const outgoing=Array.from({length:i+1},()=>constant(zero));
    for (let h=i; h>=1; --h) {
      const lambda=Q((nu+h)*columns,h);
      const hold=divide(constant(lambda),[lambda.sub(x),Q(-1),zero]);
      const w=multiply(active[h],hold);
      outgoing[h]=add(outgoing[h],scale(w,Q(nu,nu+h)));
      active[h-1]=add(active[h-1],scale(w,Q(h,nu+h)));
    }
    outgoing[0]=active[0];
    incoming=outgoing;
  }
  return incoming.reduce(add,constant(zero));
}
function logVariance(jet) {
  const mean=jet[1].div(jet[0]);
  return two.mul(jet[2]).div(jet[0]).sub(mean.mul(mean));
}
function varianceRemoved(rates,x) {
  return rates.reduce((s,rate)=>{
    const a=one.div(Q(rate).sub(x));
    return s.add(a.mul(a));
  },zero);
}
function peel(jet,rates,x) {
  return rates.reduce((v,rate)=>
    multiply(v,[one.sub(x.div(Q(rate))),Q(-1,rate),zero]),jet);
}
function assert(test,tag) {
  if (!test) throw Error(tag);
}
let boards=0, tilts=0, saturatedTilts=0, factorChecks=0, normalizedChecks=0;
for (let k=1;k<=8;++k) {
  for (let m=k;m<=k+4;++m) for (let n=k;n<=k+4;++n) {
    boards++;
    const b=1+Math.max(m,n)-k;
    const rates=Array.from({length:k},(_,j)=>(m-j)*(n-k+j+1));
    const f0=original(m,n,k,zero);
    const m0=f0[1];
    assert(f0[0].eq(one),"zero-tilt mass");
    let expected=zero;
    for (let a=0;a<k;++a) for (let d=0;a+d<k;++d)
      expected=expected.add(Q(1,(m-a)*(n-d)));
    assert(expected.eq(m0),"mean");
    for (let i=1;i<=k;++i) {
      const R=Q(m*n,k);
      const mark=R.div(Q(n-k+i)).div(Q(m-i+1));
      assert(R.div(mark).eq(Q(rates[i-1])),"raw rate");
      normalizedChecks++;
    }
    for (const x of [Q(-12),Q(-3),Q(-1,4),zero,Q(1,4),Q(2*b-1,2)]) {
      ++tilts;
      const f=original(m,n,k,x);
      const physicalJet=physical(m,n,k,x);
      assert(f.every((v,i)=>v.eq(physicalJet[i])),"physical jet");
      const s=Q(b).sub(x);
      const mean=f[1].div(f[0]);
      const variance=logVariance(f);
      const bound1=Q(k).div(s.mul(s));
      const bound2=x.cmp(zero)<=0n?m0.div(s):Q(b).mul(m0).div(s.mul(s));
      assert(variance.cmp(mean.div(s))<=0n,"tilted mean curvature");
      for (const [kind,qs] of [["antidiagonal",rates],
        ...(Math.min(m,n)===k?[["row minimum",Array(k).fill(Math.max(m,n))]]:[])]) {
        if (kind==="row minimum") saturatedTilts++;
        factorChecks++;
        const removed=varianceRemoved(qs,x);
        const residual=logVariance(peel(f,qs,x));
        assert(residual.eq(variance.sub(removed)),"residual variance identity");
        assert(residual.cmp(zero)>=0n,"negative residual variance");
        assert(residual.cmp(bound1.sub(removed))<=0n,"cone upper bound");
        assert(residual.cmp(bound2.sub(removed))<=0n,"mean-refined bound");
      }
    }
  }
}
const receipt={boards,tilts,saturatedTilts,factorChecks,normalizedChecks,
  rankRange:[1,8],surplusRange:[0,4],result:"passed"};
console.log(JSON.stringify(receipt));
