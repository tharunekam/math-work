import { readFileSync } from 'node:fs';
import { verifyChangingFiber } from './changing-fiber-verify.mjs';

const certificates = JSON.parse(readFileSync(new URL('./square-first-nine-certificates.json', import.meta.url), 'utf8'));
const curves = [[[2,11,802001],[0,4,12,36454,39480]],[[3,4,216319],[0,1,8,2408,18026]],[[1,4,731089],[0,15,35,191,182771]],[[1,5,2372741],[0,3,355,54288,474547]],[[3,16,17073811],[0,8,16,251,355704]],[[4,17,11571037],[0,6,12,315,170162]],[[4,21,1398037],[0,2,3,6,16643]],[[5,16,131461],[0,3,5,1643,12600]],[[8,11,820091],[0,3,4,6,9319]]];

for (const [i, [values, expected]] of curves.entries()) {
  const coefficients = values.map(BigInt);
  const [a, b, c] = coefficients;
  const P = a*b*c, S = a*b + a*c + b*c, T = a+b+c;
  const A = 81n*P*T - 27n*S*S;
  const B = 729n*P*P - 243n*P*S*T + 54n*S**3n;
  const discriminant = -4n*A**3n - 27n*B**2n;
  if (discriminant <= 0n || discriminant >= 10n**55n || A*A >= 10n**38n) {
    throw Error('Height bounds on curve ' + values.join(','));
  }
  const report = verifyChangingFiber({coefficients, expected, indexExponent: 145,
    firstOnly: true, baseLimit: 65183, maxRef: 5}, certificates[i]);
  console.log(JSON.stringify({coefficients: values, ...report}));
}
