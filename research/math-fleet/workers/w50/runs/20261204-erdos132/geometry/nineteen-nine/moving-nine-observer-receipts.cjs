'use strict';
function verify(word, rows) {
  if (!/^[0-6]{36}$/.test(word) || new Set(word).size !== 7) throw Error('nine-site seven-label word required');
  if (rows.length !== 8) throw Error('all eight first-spoke ranges required');
  const seen = new Set();
  let spectra = 0, fields = 0, maximum = 9, seconds = 0;
  const ranges = [];
  for (const row of rows) {
    const r = row.record, first = r.first;
    if (row.word !== word || r.word !== word || !Number.isInteger(first) || first < 0 || first > 7 || r.last !== first + 1 || seen.has(first)) throw Error('invalid or repeated range');
    seen.add(first);
    if (row.open.length || r.generic.length) throw Error('unclosed observer range');
    if (r.order.length !== 9 || new Set(r.order).size !== 9 || r.order.some(i => !Number.isInteger(i) || i < 0 || i > 8)) throw Error('invalid pin order');
    if (r.nodes.length !== 10 || r.nodes.some(x => !Number.isInteger(x) || x < 0)) throw Error('invalid node counts');
    let count = 0;
    for (const spectrum of r.finite) {
      if (!spectrum.grades.length) throw Error('ungraded finite spectrum');
      for (const grade of spectrum.grades) {
        if (grade.open) throw Error('open field grade');
        if (!grade.empty) {
          if (!Number.isInteger(grade.maximumThroughFourteen) || grade.maximumThroughFourteen < 9 || grade.maximumThroughFourteen >= 14 || grade.witness) throw Error('fourteen-point field survives');
          maximum = Math.max(maximum, grade.maximumThroughFourteen);
        }
        count++;
      }
    }
    spectra += r.finite.length; fields += count; seconds += row.seconds;
    ranges.push({first, last:r.last, spectra:r.finite.length, fields:count, nodes:r.nodes, leaves:r.leaves, sourceCommit:row.sourceCommit});
  }
  ranges.sort((a,b) => a.first-b.first);
  return {word, ranges, spectra, fields, genericProfiles:0, openGrades:0, maximumAtFiniteSpectra:maximum, seconds};
}
module.exports={verify};
if(require.main===module){const fs=require('node:fs');const [word,...files]=process.argv.slice(2);console.log(JSON.stringify(verify(word,files.map(p=>JSON.parse(fs.readFileSync(p,'utf8'))))));}
