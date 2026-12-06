"use strict";
const calibration = require("./cutoff-350-calibration");
const fourier = require("./cutoff-350-fourier");
const minors = require("./cutoff-350-minors");
const small = require("./cutoff-350-small");
const medium = require("./cutoff-350-medium");
const capacity = require("./cutoff-350-capacity");
const gram = require("./natural-profile/finite-gram-constants");
const shape = require("./interpolation-shape");

function verify(profile) {
  const check = (b, label) => { if (!b) throw new Error(label); };
  const calibrationResult = calibration.verify();
  const fourierResult = fourier.verify(350,374);
  check(BigInt(fourierResult.worst.upper) <= 142010000n, "two sine Fourier moment");
  const gramResult = gram.verify(350, 374);
  check(BigInt(gramResult.naturalSquaredNormMaximum) <= 1391000000n, "row norm");
  check(BigInt(gramResult.diagonalRange) <= 227870000n, "diagonal spread");
  check(BigInt(gramResult.individualRowRange) <= 752495000n, "row spread");
  const natural = shape.verify(profile, 350, 0);
  check(BigInt(natural.maximumRawEntry) <= 1724000000n, "natural entry");
  const minorResult = minors.verify(350, natural.minimumRawOverlap);
  check(minorResult.K1 <= 14.033 && minorResult.K2 <= 36.873 && minorResult.h2 <= 12.460, "deletion bounds");
  const perturbed = shape.verify(profile, 350, 147);
  check(BigInt(perturbed.minimumRawOverlap) >= 290650000n, "perturbed overlap");
  check(BigInt(perturbed.maximumRawEntry) <= 3433870000n, "perturbed entry");
  const smallShape = shape.verify(profile, 350, 15);
  check(BigInt(smallShape.minimumRawOverlap) >= 364000000n, "small displacement overlap");
  const capacityResult = capacity.verify(profile, shape);
  const smallResult = small.verify();
  const mediumResult = medium.verify();
  return {orders: [350,374], exponentCoefficient: "1/256", calibration: calibrationResult,
    fourier: fourierResult, gram: gramResult, smallShape, natural, minor: minorResult, perturbed, capacity: capacityResult,
    small: smallResult, medium: mediumResult};
}
module.exports = {verify};
if (require.main === module) {
  const fs = require("node:fs");
  const profile = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  console.log(JSON.stringify(verify(profile), null, 2));
}
