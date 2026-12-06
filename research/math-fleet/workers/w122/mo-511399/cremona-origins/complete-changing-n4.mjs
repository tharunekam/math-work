import { readFileSync } from 'node:fs';
import { verifyChangingFiber } from './changing-fiber-verify.mjs';

const certificates = JSON.parse(readFileSync(new URL('./changing-n4-certificate.json', import.meta.url), 'utf8'));
const report = verifyChangingFiber({
  coefficients: [1n, 191n, 19668325563220n],
  expected: [0, 120, 168, 569, 102975526508],
  indexExponent: 182,
}, certificates);
console.log(JSON.stringify(report));
