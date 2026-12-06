import {genericCover} from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const expected = [
  {
    "abc": [
      1,
      15,
      2926
    ],
    "marks": [
      "8",
      "24",
      "194"
    ]
  },
  {
    "abc": [
      1,
      14,
      2717
    ],
    "marks": [
      "120",
      "193",
      "360"
    ]
  },
  {
    "abc": [
      1,
      14,
      37843
    ],
    "marks": [
      "120",
      "360",
      "2702"
    ]
  },
  {
    "abc": [
      1,
      2926,
      567645
    ],
    "marks": [
      "8",
      "24",
      "193"
    ]
  },
  {
    "abc": [
      1,
      37843,
      102251787
    ],
    "marks": [
      "120",
      "360",
      "2701"
    ]
  }
];
const proofs = [];
for (const model of expected) {
  const proof = genericCover(model.abc);
  const marks = proof.marks.map(([x]) => x);
  if (JSON.stringify(marks) !== JSON.stringify(model.marks)) {
    throw Error('Complete input set changed for '+model.abc.join(','));
  }
  proofs.push(proof);
}
console.log(JSON.stringify({completeCurves: proofs.length, proofs}));
