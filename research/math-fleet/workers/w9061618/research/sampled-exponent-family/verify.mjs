"use strict";

function verify() {
  let pairs = 0, dyadicScales = 0, massCases = 0;
  for (let v = 1n; v <= 12n; v++) {
    for (let u = v+1n; u <= 2n*v; u++) {
      pairs++;
      const H = 2n*(u+v);
      for (let a = u; a <= u+32n; a++) {
        const next = (2n*v*a)/u + 1n;
        const t = 1n << a, y = 1n << next, C = 2n**u;
        const retained = t**(2n*v), cap = 1024n*t**H;
        if (2n*retained > y**u || y**u > C*retained || cap > 128n*y**H)
          throw new Error("dyadic transition");
        const lower = t**u/C, upper = t**u;
        for (const m of [lower,(lower+upper)/2n,upper]) {
          const mass = m+retained;
          if (t**v > m || y**u > C*mass || mass > y**u)
            throw new Error("stage calibration");
          if (cap**u > (1024n**u*C**H)*m**H)
            throw new Error("all-cutoff bound");
          if (cap**v > 1024n**v*mass**(u+v))
            throw new Error("cofinal bound");
          massCases++;
        }
        dyadicScales++;
      }
    }
  }
  return { pairs, dyadicScales, massCases };
}

console.log(JSON.stringify(verify(), null, 2));
