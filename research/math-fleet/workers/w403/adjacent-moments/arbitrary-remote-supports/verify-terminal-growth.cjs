'use strict';
function check(value, label) { if (!value) throw new Error(label); }
function valuation(x) {
  if (!x) throw new Error('zero has no finite valuation');
  let v = 0;
  while (!(x & 1n)) { x >>= 1n; v++; }
  return v;
}
function odd(x) { return x >> BigInt(valuation(x)); }
function logCeil(x) { return x === 1n ? 0 : (x-1n).toString(2).length; }
function moment(d, offsets) {
  const elementary = [1n];
  for (const e of offsets) {
    elementary.push(0n);
    for (let q = elementary.length-1; q > 0; q--)
      elementary[q] += elementary[q-1] << BigInt(e);
  }
  let value = 0n, factor = 1n;
  for (let q = 0; q < elementary.length; q++) {
    value += factor * elementary[q];
    factor *= d + BigInt(q);
  }
  return value;
}
function nextMask(d, targetInverseDenominator, n) {
  const s = valuation(d), offsets = [];
  for (let j = 0; j < n; j++) {
    const difference = targetInverseDenominator * moment(d,offsets) - 1n;
    const e = valuation(difference)-s;
    check(e > (offsets.at(-1)||0), 'increasing positions');
    offsets.push(e);
  }
  return offsets;
}
// Recover both actual masks bit by bit from the two necessary identities.
function fixedPrefixes(A,g,smallOrd,H) {
  const K = 1n << BigInt(A);
  const Q = K + BigInt(g);
  const s = valuation(Q);
  check(s < A,'separated terminal orders');
  let f = 1n;
  for (let i = 0; i < g; i++) f *= odd(K+BigInt(i));
  check((f-1n) % (1n<<BigInt(s+1)) === 0n,'compatible constant');
  const ordinary = [], exceptional = [];
  let C = 0n, B = 0n;
  const difference = () => smallOrd ?
      moment(K,ordinary)-f*moment(Q,exceptional) :
      moment(K,exceptional)-f*moment(Q,ordinary);
  for (let e = 1; e < H; e++) {
    const bit = 1n << BigInt(e);
    if (difference() & (bit << BigInt(s))) {
      if (smallOrd) { exceptional.push(e); B |= bit; }
      else { ordinary.push(e); C |= bit; }
    }
    if ((moment(1n,ordinary)-moment(3n,exceptional)) & bit) {
      if (smallOrd) { ordinary.push(e); C |= bit; }
      else { exceptional.push(e); B |= bit; }
    }
    check(!(difference() & ((bit << BigInt(s+1))-1n)),'terminal bit');
    check(!((moment(1n,ordinary)-moment(3n,exceptional)) & (2n*bit-1n)),'base bit');
  }
  return [C,B];
}
function replay() {
  let oddRatio = 0, uniformMoment = 0, viable = 0, prefixBits = 0, smallGaps = 0;
  let F = 1n;
  const examples = [];
  for (let g = 2; g <= 192; g++) {
    const d = BigInt(g);
    F *= odd(d-1n);
    const ell = (d-1n).toString(2).length-1, s = valuation(d);
    for (let A = Math.max(4,ell+1); A <= 64; A++) {
      const K = 1n<<BigInt(A), Q = K+d;
      let f = 1n;
      for (let i = 0; i < g; i++) f *= odd(K+BigInt(i));
      const mod = 1n<<BigInt(A-ell);
      check((f-F)%mod === 0n,'odd factorial stabilization');
      oddRatio++;
      for (const U of [[],[1,3,8],[3,4,10,11]]) {
        check((moment(K,U)-1n)%(2n*K) === 0n,'small terminal field');
        check((moment(Q,U)-moment(d,U))%K === 0n,'large terminal field');
        uniformMoment++;
      }
      if (g === 2 || g === 3) {
        check(valuation(f-1n)-valuation(Q) === A-1,'small-gap minimum');
        smallGaps++;
      }
    }
    if (g < 4 || valuation(F-1n) <= s) continue;
    viable++;
    const E = nextMask(d,F,24);
    const Cg = logCeil(F)+logCeil(d+1n)+5;
    let sum = 0;
    for (let i = 0; i < E.length; i++) {
      sum += E[i];
      check(BigInt(sum) <= (BigInt(Cg)<<BigInt(i+1)), 'uniform prefix bound');
      for (const U of [E.slice(0,i),E.slice(0,i).concat([E[i]+1,E[i]+5])]) {
        check(valuation(F*moment(d,U)-1n) === E[i]+s,'next discrepancy');
      }
      prefixBits++;
    }
    // Independently fix one bit at a time by testing the next modulus.
    const brute = [];
    for (let e = 1; e <= 36; e++)
      if (((F*moment(d,brute)-1n)>>(BigInt(e+s)))&1n) brute.push(e);
    check(JSON.stringify(brute.filter(e=>e<=E.at(-1))) ===
        JSON.stringify(E.filter(e=>e<=36)), 'bitwise inverse');
    if (examples.length < 12) examples.push({g,s,first:E.slice(0,10)});
  }
  let twoBlockChecks=0;
  for (let A=4; A<=32; A++) for (const g of [2,3]) for (const smallOrd of [false,true]) {
    const h=A-1,X=1n<<BigInt(h), [C,B]=fixedPrefixes(A,g,smallOrd,3*h+2);
    const M=(smallOrd?B:C)/X, mod=X*X;
    check((C-3n*B)%(2n*X*X)===0n,'low constants');
    check((M+1n)%X===0n,'initial full block');
    const [numerator,denominator]=g===2?(smallOrd?[-2n,1n]:[2n,3n]):
        (smallOrd?[-5n,3n]:[1n,9n]);
    check((denominator*(M+1n)-numerator*X)%mod===0n,'second full block');
    if (smallOrd && g===2) {
      check((3n*(C/X+3n)+34n*X)%mod===0n,'ordinary second block');
    }
    const low=(smallOrd && g===2) ? (C/X)/X : (smallOrd ? (B/X)/X : B/X);
    const first=(smallOrd && g===2) ? 6 : (smallOrd ? 3 : 0);
    for (let j=first; j<h; j++)
      check(((low>>BigInt(j))&1n)===BigInt((j-first+1)%2),'required alternating run');
    twoBlockChecks++;
  }
  return {twoBlockChecks,oddFactorialResidues:oddRatio,uniformMomentChecks:uniformMoment,
    admissibleLimitingGaps:viable,verifiedPrefixPositions:prefixBits,
    minimumExponentSmallGapChecks:smallGaps,examples};
}
module.exports = {replay,nextMask,fixedPrefixes};
if (require.main === module) console.log(JSON.stringify(replay(),null,2));
