import { readFileSync } from 'node:fs';
import { verifyChangingFiber } from './changing-fiber-verify.mjs';

const certificates = JSON.parse(readFileSync(new URL('./square-first-four-certificates.json', import.meta.url), 'utf8'));
const curves = [
  {
    "coefficients": [
      1,
      2,
      542089
    ],
    "expected": [
      0,
      3,
      80,
      3363,
      271043
    ]
  },
  {
    "coefficients": [
      1,
      8,
      24641
    ],
    "expected": [
      0,
      1,
      528,
      3079,
      17955
    ]
  },
  {
    "coefficients": [
      1,
      15,
      1162
    ],
    "expected": [
      0,
      2,
      24,
      846,
      1520
    ]
  },
  {
    "coefficients": [
      1,
      18,
      83215
    ],
    "expected": [
      0,
      17,
      168,
      440,
      4622
    ]
  }
];

for (const [i, curve] of curves.entries()) {
  const report = verifyChangingFiber({
    coefficients: curve.coefficients.map(BigInt),
    expected: curve.expected,
    indexExponent: 126,
    firstOnly: true,
    baseLimit: 12000,
    maxRef: 7,
  }, certificates[i]);
  console.log(JSON.stringify({ coefficients: curve.coefficients, ...report }));
}
