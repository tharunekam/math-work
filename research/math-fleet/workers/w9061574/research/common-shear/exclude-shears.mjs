/**
 * Check positive and negative common horizontal shifts, for unrestricted
 * horizontal order. Run: node exclude-shears.mjs [maxVertical] [maxShift]
 */
import {coarseBound, possibleOrders} from "./exclude-stationary.mjs";

const primeLimit = 10000;

function smallFactorRows(D, U) {
  const width = 2*U + 1;
  const factors = Array.from({length: D*width}, () => []);
  const composite = new Uint8Array(primeLimit + 1);
  for (let p = 2; p <= primeLimit; p++) {
    if (composite[p]) continue;
    for (let j = p*p; j <= primeLimit; j += p) composite[j] = 1;
    if (p < 5) continue;
    let e = 1, residue = 2;
    while (residue !== 1) { residue = residue * 2 % p; e++; }
    const powers = new Map();
    residue = 1;
    for (let r = 0; r < e; r++) {
      powers.set(residue, r);
      residue = residue * 2 % p;
    }
    for (let d = 1, z = 1; d <= D; d++) {
      z = z * 3 % p;
      if (!powers.has(z)) continue;
      const first = (powers.get(z) + U) % e;
      for (let j = first; j < width; j += e) factors[(d-1)*width+j].push({p,e});
    }
  }
  return factors;
}

function checkShears(D, U) {
  const rows = smallFactorRows(D,U);
  const width = 2*U+1;
  let worst = {numerator: 0n, denominator: 1n}, worstPair;
  const unresolved = [];
  for (let d = 1, three = 3n; d <= D; d++, three *= 3n) {
    for (let u = -U; u <= U; u++) {
      const two = 1n << BigInt(Math.abs(u));
      let value = u < 0 ? two*three - 1n : two-three;
      if (value < 0n) value = -value;
      const known = rows[(d-1)*width+u+U];
      let result;
      for (const [cutoff, depths] of [[64,[0,3]], [256,[3,5]], [1024,[5,6]], [4096,[6,7]]]) {
        const profile = possibleOrders(value, known, cutoff, primeLimit);
        for (const depth of depths) {
          result = coarseBound(profile, depth);
          if (result.numerator < result.denominator) break;
        }
        if (result.numerator < result.denominator) break;
      }
      if (result.numerator >= result.denominator) { unresolved.push([d,u]); continue; }
      if (result.numerator*worst.denominator > worst.numerator*result.denominator) {
        worst = result; worstPair = [d,u];
      }
    }
  }
  let g = worst.numerator, h = worst.denominator;
  while (h) [g,h] = [h,g%h];
  return {maxVertical: D, maxAbsoluteShift: U, checked: D*width, unresolved,
    worstPair, largestCertifiedUpperBound: (worst.numerator/g)+"/"+(worst.denominator/g)};
}

const D = Number(process.argv[2] || 30), U = Number(process.argv[3] || 360);
if (![D,U].every(Number.isSafeInteger) || D < 1 || U < 0) throw Error("invalid search rectangle");
const receipt = checkShears(D,U);
console.log(JSON.stringify(receipt,null,2));
if (receipt.unresolved.length) process.exitCode = 1;
