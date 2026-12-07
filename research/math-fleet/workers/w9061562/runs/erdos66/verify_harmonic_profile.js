// Exact finite replay for the harmonic self-convolution and prefix rounding.
"use strict";

function gcd(a, b) {
  if (a < 0n) a = -a;
  while (b !== 0n) {
    const remainder = a % b;
    a = b;
    b = remainder;
  }
  return a;
}

function fraction(a, b = 1n) {
  if (b <= 0n) throw new Error("denominator must be positive");
  const divisor = gcd(a, b);
  return [a / divisor, b / divisor];
}
function add([a, b], [c, d]) { return fraction(a*d + b*c, b*d); }
function sub([a, b], [c, d]) { return fraction(a*d - b*c, b*d); }
function mul([a, b], [c, d]) { return fraction(a*c, b*d); }
function le([a, b], [c, d]) { return a*d <= b*c; }
function eq([a, b], [c, d]) { return a === c && b === d; }
function floor([a, b]) { if (a < 0n) throw new Error("negative input"); return a / b; }

function verify(horizon) {
  const zero=fraction(0n), one=fraction(1n), half=fraction(1n,2n);
  const target=[one], increment=[one], defect=[zero], weights=[one];
  const bits=[], selected=[];
  let totalDefect=zero, mass=zero, previousFloor=0n;
  for (let n=0; n<=horizon; ++n) {
    if (n) {
      increment.push(fraction(1n,BigInt(n)));
      target.push(add(target[n-1], increment[n]));
      let curvature=sub(increment[n-1],increment[n]);
      for (let j=1; j<n; ++j)
        curvature=add(curvature,mul(defect[j],defect[n-j]));
      defect.push(mul(half,curvature));
      totalDefect=add(totalDefect,defect[n]);
      weights.push(sub(one,totalDefect));
      if (!le(zero,weights[n]) || !le(weights[n],weights[n-1]))
        throw new Error("weight bound at " + n);
    }
    mass=add(mass,weights[n]);
    const newFloor=floor(mass);
    const bit=newFloor-previousFloor;
    if (bit!==0n && bit!==1n) throw new Error("not a bit");
    bits.push(fraction(bit));
    if (bit===1n) selected.push(n);
    previousFloor=newFloor;
    let convolution=zero, mixed=zero, quadratic=zero, ordered=zero;
    for (let i=0; i<=n; ++i) {
      const j=n-i, di=sub(bits[i],weights[i]), dj=sub(bits[j],weights[j]);
      convolution=add(convolution,mul(weights[i],weights[j]));
      mixed=add(mixed,mul(di,weights[j]));
      quadratic=add(quadratic,mul(di,dj));
      ordered=add(ordered,mul(bits[i],bits[j]));
    }
    if (!eq(convolution,target[n])) throw new Error("target at " + n);
    if (!le(fraction(-1n),mixed) || !le(mixed,one)) throw new Error("mixed at " + n);
    if (!eq(sub(ordered,target[n]),add(add(mixed,mixed),quadratic)))
      throw new Error("quadratic decomposition at " + n);
  }
  return {horizon, targetsChecked:horizon+1, selected, exactRationalArithmetic:true};
}
console.log(JSON.stringify(verify(96)));
