"use strict";
const calibration = require("./cutoff-375-calibration");
const minors = require("./cutoff-375-minors");
const small = require("./cutoff-375-small");
const medium = require("./cutoff-375-medium");
const capacity = require("./cutoff-375-capacity");
const gram = require("./natural-profile/finite-gram-constants");
const shape = require("./interpolation-shape");

function verify(profile) {
  const check = (b, label) => { if (!b) throw new Error(label); };
  const calibrationResult = calibration.verify();
  const gramResult = gram.verify(375, 399);
  check(BigInt(gramResult.naturalSquaredNormMaximum) <= 1391000000n, "row norm");
  check(BigInt(gramResult.diagonalRange) <= 227870000n, "diagonal spread");
  check(BigInt(gramResult.individualRowRange) <= 752495000n, "row spread");
  const natural = shape.verify(profile, 375, 0);
  check(BigInt(natural.maximumRawEntry) <= 1724000000n, "natural entry");
  const minorResult = minors.verify(375, natural.minimumRawOverlap);
  check(minorResult.K1 <= 13.368 && minorResult.K2 <= 35.014 && minorResult.h2 <= 11.110, "deletion bounds");
  const perturbed = shape.verify(profile, 375, 150);
  check(BigInt(perturbed.minimumRawOverlap) >= 294100000n, "perturbed overlap");
  check(BigInt(perturbed.maximumRawEntry) <= 3454060000n, "perturbed entry");
  const capacityResult = capacity.verify(profile, shape);
  const smallResult = small.verify();
  const mediumResult = medium.verify();
  return {orders: [375,399], exponentCoefficient: "1/256", calibration: calibrationResult,
    gram: gramResult, natural, minor: minorResult, perturbed, capacity: capacityResult,
    small: smallResult, medium: mediumResult};
}
module.exports = {verify};
if (require.main === module) {
  const fs = require("node:fs");
  const profile = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  console.log(JSON.stringify(verify(profile), null, 2));
}
