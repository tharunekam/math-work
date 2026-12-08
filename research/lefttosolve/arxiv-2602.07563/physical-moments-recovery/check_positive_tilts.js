"use strict";
// Exact rational checks for the positive Esscher-tilt identity on physical square boards.
// Run with Node.js. The all-orders argument is in PositiveTiltedCumulants.md.
function verifyPositiveTilts(maxSide = 20, orders = 8, terms = 12) {
  function gcd(a, b) {
    if (a < 0n) a = -a;
    if (b < 0n) b = -b;
    while (b) [a, b] = [b, a % b];
    return a;
  }
  function frac(a, b = 1n) {
    if (!b) throw Error("zero denominator");
    const g = gcd(a, b) * (b < 0n ? -1n : 1n);
    return [a/g, b/g];
  }
  const add = ([a,b],[c,d]) => frac(a*d+b*c,b*d);
  const sub = ([a,b],[c,d]) => frac(a*d-b*c,b*d);
  const mul = ([a,b],[c,d]) => frac(a*c,b*d);
  const pow = ([a,b],r) => [a**BigInt(r),b**BigInt(r)];
  const sign = ([a,b],[c,d]) => a*d === b*c ? 0 : a*d > b*c ? 1 : -1;
  const zero = [0n,1n], one = [1n,1n];
  function check(test, label) { if (!test) throw Error(label); }
  // Reconstruct the numerator and all denominator factors from the physical
  // recurrence using the same scaling as check_square_stable.js.
  function physical(k) {
    const degree = k*(k-1)/2;
    let L = 1n;
    for (let i=2n; i<=BigInt(k); i++) L = L*i/gcd(L,i);
    const B=L*L, poles=[], row=()=>Array(degree+3).fill(0n);
    let prev=[row()]; prev[0][0]=1n;
    for (let i=1; i<=k; i++) {
      const next=Array.from({length:i+1},row);
      for (let j=0; j<=i; j++) {
        const a=j<i ? B*BigInt(k*(i-j))/BigInt((k-j)*i) : 0n;
        const c=B*BigInt(k*(i-j+1))/BigInt(i);
        if (j<i) poles.push(a);
        for (let p=0; p<=degree+2; p++) {
          let value=j<i ? L/BigInt(k-j)*prev[j][p] : 0n;
          if (j) value+=L*prev[j-1][p];
          if (j && p) value+=c*next[j-1][p-1];
          if (p) value+=a*next[j][p-1];
          next[j][p]=value;
        }
      }
      prev=next;
    }
    const numerator=prev[k];
    for (const a of poles) {
      for (let p=degree+2;p>0;p--) numerator[p]-=a*numerator[p-1];
    }
    const scale=L**BigInt(k);
    check(numerator.every(a=>a%scale===0n),"nonintegral physical numerator");
    check(numerator[0]===scale && numerator[degree]!==0n &&
      numerator[degree+1]===0n && numerator[degree+2]===0n,"physical degree");
    return {B,poles,numerator:numerator.slice(0,degree+1).map(v=>v/scale)};
  }
  // Newton power sums of the numerator after z = x + (1-x)u,
  // subtracted from the powers of the individual denominator reciprocals.
  function logDerivatives(model, x, count, poleRemoved = false) {
    const {B,poles,numerator}=model, [A,D]=x;
    const delta=poleRemoved ? D : D-A;
    const poly=Array(count+1).fill(0n);
    poly[0]=numerator.at(-1);
    let scale=1n;
    for (let j=numerator.length-2; j>=0; j--) {
      scale*=B*D;
      for (let r=count;r>=1;r--) poly[r]=A*poly[r]+delta*poly[r-1];
      poly[0]=A*poly[0]+scale*numerator[j];
    }
    check(poly[0]>0n,"positive numerator at the tilt");
    const common=poly.reduce((g,a)=>gcd(g,a),0n);
    const P=poly.map(a=>a/common), powers=[1n], zeroSums=[0n], values=[zero];
    for (let r=1;r<=count;r++) powers.push(powers[r-1]*P[0]);
    const finitePoles=poleRemoved ? poles.filter(a=>a!==B) : poles;
    const alphas=finitePoles.map(a=>frac(a*delta,B*D-a*A));
    const lcm=alphas.reduce((d,[,b])=>d/gcd(d,b)*b,1n);
    const numerators=alphas.map(([a,b])=>a*(lcm/b));
    for (let r=1;r<=count;r++) {
      // zeroSums[r] equals the Newton sum multiplied by P[0]^r.
      let t=-BigInt(r)*P[r]*powers[r-1];
      for (let j=1;j<r;j++) t-=P[j]*zeroSums[r-j]*powers[j-1];
      zeroSums.push(t);
      const p=BigInt(r), dp=lcm**p;
      const denominatorSum=numerators.reduce((acc,a)=>acc+a**p,0n);
      values.push(frac(denominatorSum*powers[r]-t*dp,dp*powers[r]));
    }
    return values;
  }
  const tilts=[[0n,1n],[1n,8n],[1n,4n],[1n,2n],[3n,4n],[7n,8n]];
  const rows=[];
  for (let k=2;k<=maxSide;k++) {
    const model=physical(k), pole=frac(BigInt(2*k-1));
    const H=logDerivatives(model,zero,orders+terms);
    const endpoint=logDerivatives(model,one,orders,true).map(v=>sub(zero,v));
    const n=BigInt(k-1);
    check(sign(endpoint[1],frac(n*n))===0,"first endpoint correction");
    if (orders>=2) check(sign(endpoint[2],frac(n**4n+n*(n-1n)*(2n*n+1n)))===0,
      "second endpoint correction");
    let mean=zero;
    for (let j=1n;j<=BigInt(k);j++) mean=add(mean,frac(BigInt(k),j*j));
    check(sign(mean,H[1])===0,"square assignment mean");
    let last=null, lastDeficit=null, bounds=0, tiltEdges=0, orderEdges=0, endpointEdges=0;
    for (const x of tilts) {
      const G=logDerivatives(model,x,orders);
      const y=sub(one,x), deficits=[zero];
      for (let r=1;r<=orders;r++) {
        check(sign(G[r],pole)<0,"pole upper bound");
        if (r>1) { check(sign(G[r],G[r-1])>0,"successive order"); orderEdges++; }
        if (last) { check(sign(G[r],last[r])>0,"successive tilt"); tiltEdges++; }
        deficits.push(mul(sub(pole,G[r]),pow([y[1],y[0]],r)));
        check(sign(endpoint[r],deficits[r])>0,"exact endpoint coefficient");
        if (lastDeficit) {
          check(sign(deficits[r],lastDeficit[r])>0,"endpoint quotient");
          endpointEdges++;
        }
        if (k===2) {
          check(sign(endpoint[r],one)===0,"rank-two endpoint coefficient");
          const ratio=frac(x[1]-x[0],2n*x[1]-x[0]);
          check(sign(G[r],sub(pole,pow(ratio,r)))===0,"rank-two closed form");
        }
        let weight=pow(y,r), mass=zero, sum=zero;
        for (let m=0;m<terms;m++) {
          mass=add(mass,weight);
          sum=add(sum,mul(weight,H[m+r]));
          weight=mul(mul(weight,x),frac(BigInt(m+r),BigInt(m+1)));
        }
        const tail=sub(one,mass);
        const lower=add(sum,mul(tail,H[terms+r])), upper=add(sum,mul(tail,pole));
        check(sign(G[r],lower)===sign(x,zero) && sign(upper,G[r])===sign(x,zero),
          "negative-binomial average bounds");
        bounds++;
      }
      last=G; lastDeficit=deficits;
    }
    rows.push({side:k,tilts:tilts.length,orders,terms,bounds,tiltEdges,orderEdges,endpointEdges,
      endpointConstants: endpoint.slice(1).map(([a,b])=>a.toString()+"/"+b.toString())});
  }
  return rows;
}
if (typeof module !== "undefined" && require.main === module) {
  console.log(JSON.stringify(verifyPositiveTilts(),null,2));
}
