import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";

// H_n = n! Q^n [x^n] (1+(P/Q)((1+x)^7-1))^q.
function scaledCoefficient(r,P,Q,q) {
  const choose=[1n,7n,21n,35n,35n,21n,7n,1n];
  const H=[1n];
  for (let n=1; n<=r; n++) {
    let sum=0n, factor=1n;
    for (let j=1; j<=Math.min(7,n); j++) {
      sum+=BigInt((q+1)*j-n)*choose[j]*factor*H[n-j];
      factor*=BigInt(n-j)*Q;
    }
    H.push(P*sum);
  }
  return H[r];
}

// Independently expand the binomial power and its occupied-label terms.
function directCoefficient(r,P,Q,q) {
  let power=[1n], factorial=1n;
  for (let i=2; i<=r; i++) factorial*=BigInt(i);
  let denominator=1n, value=0n;
  const A=[0n,7n,21n,35n,35n,21n,7n,1n];
  for (let k=0; k<=r; k++) {
    if (k>0) denominator*=BigInt(k);
    let falling=1n;
    for (let j=0; j<k; j++) falling*=BigInt(q-j);
    value+=(power[r]??0n)*P**BigInt(k)*Q**BigInt(r-k)*(factorial/denominator)*falling;
    const next=new Array(r+1).fill(0n);
    for (let i=0; i<power.length; i++) {
      for (let j=1; j<=7 && i+j<=r; j++) next[i+j]+=power[i]*A[j];
    }
    power=next;
  }
  return value;
}

function minimumOrder(S) {
  const targetFloor=(S-2)*(S-3)/2+3;
  const cap=626*targetFloor;
  let q=Math.floor(Math.sqrt(2*cap)/4);
  const threshold=q=>(4*q-1)*(4*q-2)/2+2;
  while (threshold(q+1)<cap) q++;
  while (threshold(q)>=cap) q--;
  assert.ok(threshold(q)<cap && threshold(q+1)>=cap);
  return q;
}

export function denseUpper(S) {
  const r=Math.ceil(S/2), q0=minimumOrder(S);
  const P=BigInt(S)*2187n, Q=BigInt(4*q0-S)*14197n;
  const H=scaledCoefficient(r,P,Q,q0);
  let factorial=1n, falling=1n;
  for (let j=0; j<r; j++) {
    factorial*=BigInt(j+1);
    falling*=BigInt(7*q0-j);
  }
  const numerator=BigInt(6*q0+60)**BigInt(r)*H**4n;
  const denominator=P**BigInt(S)*factorial*falling**4n*Q**BigInt(4*r-S);
  assert.ok(numerator<denominator, "dense tuple bound at S="+S);
  return Number((1000000n*numerator+denominator-1n)/denominator);
}

// Independent coefficient evaluation using binomial mixtures:
// (1+yA(X))^q = sum_i binom(q,i)(1-y)^(q-i)y^i(1+X)^(7i).
function binomialMixture(r,P,Q,q) {
  const complement=Q-P;
  let weight=complement**BigInt(q), coefficient=0n;
  let binomial=0n, degree=0;
  for (let i=0; i<=q; i++) {
    while (degree<7*i) {
      degree++;
      if (degree===r) binomial=1n;
      else if (degree>r) binomial=binomial*BigInt(degree)/BigInt(degree-r);
    }
    coefficient+=weight*binomial;
    if (i<q) weight=weight*BigInt(q-i)*P/(BigInt(i+1)*complement);
  }
  let factorial=1n;
  for (let i=2; i<=r; i++) factorial*=BigInt(i);
  const scale=Q**BigInt(q-r);
  assert.equal((coefficient*factorial)%scale,0n);
  return coefficient*factorial/scale;
}

export function verifyUniformFarBand() {
  const mixtureCases=[58,59,60,124,256,512];
  for (const S of mixtureCases) {
    const r=Math.ceil(S/2), q=minimumOrder(S), P=BigInt(S)*2187n;
    const Q=BigInt(4*q-S)*14197n;
    assert.equal(scaledCoefficient(r,P,Q,q),binomialMixture(r,P,Q,q));
  }
  for (let n=0; n<=12; n++) {
    assert.equal(scaledCoefficient(n,53n,19n,15),directCoefficient(n,53n,19n,15));
  }
  let maximumMillionths=0, firstMaximum=0;
  for (let S=58; S<4096; S++) {
    assert.ok(minimumOrder(S)>=334 && minimumOrder(S)>=4*Math.ceil(S/2));
    const value=denseUpper(S);
    if (value>maximumMillionths) { maximumMillionths=value; firstMaximum=S; }
  }
  assert.ok(2n*618n**2n*43n**2n<57n*100n**2n*50n**2n);
  assert.ok(1957n*1000n>2718n*720n); // 6th partial sum of exp(1)
  const A=(4n**7n-3n**7n), A_d=3n**7n;
  // Raw B = 16 A(1/3)^2 d R^3 / [e x^4 * 49 * (7-R/t)^2 * t].
  // All quantities here are positive, d=6003/1000, R=4001/8000.
  function rawBound(t,u) {
    const denShift=7n*8000n*t-4001n*u;
    const num=16n*A**2n*6003n*4001n**3n*1000n*81n*(8000n*t)**2n*u;
    const den=A_d**2n*1000n*8000n**3n*2718n*49n*denShift**2n*t;
    return [num,den];
  }
  for (const [t,u,v,w] of [[25n,4n,63n,10n],[63n,10n,13n,2n]]) {
    const [bn,bd]=rawBound(t,u);
    // delta >= 1/(4*(v/w)) - 1/(24*(t/u)^2).
    const en=6n*w*t*t-v*u*u, ed=24n*v*t*t;
    const en2=2n*ed**2n+2n*en*ed+en**2n;
    assert.ok(100n*bn*(2n*ed**2n)<99n*bd*en2);
  }
  const [bn,bd]=rawBound(13n,2n);
  assert.ok(100n*bn<99n*bd);
  assert.ok(100n**70n>2n*99n**70n);
  assert.ok(27n*140n**2n*30n**2n<2n**29n);
  assert.ok(31**2<2*30**2);
  // 4 ceil(25S/4) - 1 <= 25S+2 for integral S.
  const slack=S=>626*((S-2)*(S-3)+6)-4-(25*S+2)**2;
  assert.ok(slack(4096)>0 && slack(4097)>slack(4096));
  assert.ok(slack(4098)-2*slack(4097)+slack(4096)>0);
  return {minimumS:58,lastExactS:4095,exactCases:4038,maximumMillionths,firstMaximum,
    firstQ:minimumOrder(58),uniformRatio:626,mixtureCases};

}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyUniformFarBand(),null,2));
}
