"use strict";
// The positive Fourier majorant and the signed Toeplitz perturbation are distinct operators.
function adapt(sources) {
  const out = {...sources};
  const before = "const x=opx,z=mul(min(rawF,mul(sqrtup(q(25595,1000)),rho)),power(vmax,2)),signedOp=";
  const after = "const x=opx,z=mul(mul(sqrtup(q(25595,1000)),rho),power(vmax,2)),signedOp=";
  let number = 0;
  for (const [name,src] of Object.entries(out)) {
    if (!src.includes("const x=opx,z=")) continue;
    if (src.split(before).length !== 2) throw Error("unexpected PSD block in "+name);
    out[name] = src.replace(before,after);
    number++;
  }
  if (!number) throw Error("no positive Fourier block found");
  return out;
}
module.exports={adapt};
