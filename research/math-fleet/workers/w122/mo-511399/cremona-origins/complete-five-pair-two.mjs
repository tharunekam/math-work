import { readFileSync } from 'node:fs';
import { verifyChangingFiber } from './changing-fiber-verify.mjs';

const certificates = JSON.parse(readFileSync(new URL('./five-pair-two-certificates.json', import.meta.url), 'utf8'));
const curves = [[[1,2,1217711],[0,4,220,1104,608854]],[[1,2,57206531],[0,4,1512,7564,28603264]],[[1,2,454734773],[0,256,655,737,227367385]],[[1,2,712531],[0,4,12,356264,319786259687]],[[1,2,27210751],[0,24,1064,13605374,3105744484]]];

for (const [i, [values, expected]] of curves.entries()) {
  const coefficients = values.map(BigInt);
  const [a, b, c] = coefficients;
  const P = a*b*c, S = a*b + a*c + b*c, T = a+b+c;
  const A = 81n*P*T - 27n*S*S;
  const B = 729n*P*P - 243n*P*S*T + 54n*S**3n;
  const discriminant = -4n*A**3n - 27n*B**2n;
  if (discriminant <= 0n || discriminant >= 10n**59n || A*A >= 10n**40n) {
    throw Error('Height bounds on curve ' + values.join(','));
  }
  const report = verifyChangingFiber({coefficients, expected, indexExponent: 160,
    firstOnly: true, baseLimit: 12000, maxRef: 3}, certificates[i]);
  console.log(JSON.stringify({coefficients: values, ...report}));
}
