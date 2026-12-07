function runExtendedControls(api, createMiniSat, runBaseControls) {
  const base = runBaseControls(api, createMiniSat);
  const cyclic = base.cyclic;
  const parts = [0,0,0,0,0,1,1,1,1,2,2,2,2];
  const profile = {
    id: "cyclic-pair-control", vertices: 13, holes: [],
    useMaximalityCuts: true, useMaximalArcRepresentative: true,
    signedDegrees: cyclic.directVerification.signedDegrees,
    pinnedArcs: cyclic.arcMatrix, maximumRow: 7, useSourceSetBound: true,
    pairCounts: [], fixedOrdinary: [(1 << 0) | (1 << 1) | (1 << 5)],
    ordinaryCounts: []
  };
  for (let a = 0; a < 13; a++) {
    for (let b = a + 1; b < 13; b++) {
      for (let c = b + 1; c < 13; c++) {
        if (parts[a] === parts[b] && parts[b] === parts[c]) {
          profile.holes.push((1 << a) | (1 << b) | (1 << c));
        }
      }
    }
  }
  for (let i = 1; i < 13; i++) {
    let ordinary = 0;
    const masks = [];
    for (let k = 0; k < 13; k++) {
      if (k === 0 || k === i) continue;
      const triple = [0, i, k];
      const mask = triple.reduce((z, v) => z | (1 << v), 0);
      if (profile.holes.includes(mask)) continue;
      masks.push(mask);
      const fork = triple.some(v =>
        triple.filter(w => w !== v).every(w => cyclic.arcMatrix[v][w]));
      if (!fork) ordinary++;
    }
    profile.pairCounts.push({ vertices: [0, i], ordinary });
    if (i === 1) profile.ordinaryCounts.push({ masks, target: ordinary });
  }
  const positive = api.runTemplate(profile, createMiniSat);
  if (!positive.satisfiable) throw Error("Pair and ordinary controls failed");
  const wrongPair = JSON.parse(JSON.stringify(profile));
  wrongPair.pairCounts[0].ordinary++;
  const pairNegative = api.runTemplate(wrongPair, createMiniSat);
  if (pairNegative.satisfiable) throw Error("Wrong-pair control failed");
  const wrongFixed = JSON.parse(JSON.stringify(profile));
  wrongFixed.fixedOrdinary.push((1 << 0) | (1 << 1) | (1 << 9));
  const fixedNegative = api.runTemplate(wrongFixed, createMiniSat);
  if (fixedNegative.satisfiable) throw Error("Fork-as-ordinary control failed");
  const wrongCount = JSON.parse(JSON.stringify(profile));
  wrongCount.ordinaryCounts[0].target++;
  const countNegative = api.runTemplate(wrongCount, createMiniSat);
  if (countNegative.satisfiable) throw Error("Wrong ordinary count control failed");
  return { base, pairPositive: positive.satisfiable,
    pairNegative: pairNegative.satisfiable, fixedNegative: fixedNegative.satisfiable,
    countNegative: countNegative.satisfiable, controlsPassed: 69 };
}
module.exports = { runExtendedControls };
