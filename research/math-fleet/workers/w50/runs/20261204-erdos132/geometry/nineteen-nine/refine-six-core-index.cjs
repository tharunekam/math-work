'use strict';
const {index}=require('./six-core-exchange-index.cjs');
function refine(patterns, previous, rows, closedWords) {
  const allowed=new Set(closedWords), old=new Set(previous.patternIds), removed=new Set();
  for (const {file,data:r} of rows) {
    if (!old.has(r.id) || removed.has(r.id) || patterns[r.id].join('')!==r.word) throw Error('invalid refinement anchor '+r.id);
    if (r.first!==0 || r.last!==7 || r.record.first!==0 || r.record.last!==7 || !r.record.allNineSixSubsetsChecked || r.open.length) throw Error('incomplete receipt '+file);
    if (r.indexGeneration>previous.generation || r.joint.profiles!==r.record.generic.length) throw Error('inconsistent receipt provenance '+file);
    if (r.record.ranges && JSON.stringify(r.record.ranges.slice().sort((a,b)=>a[0]-b[0]))!==JSON.stringify(Array.from({length:7},(_,i)=>[i,i+1]))) throw Error('incomplete root-spoke coverage');
    const grades=r.record.finite.concat(r.joint.finite).flatMap(s=>s.grades);
    if (grades.some(g=>g.open || (!g.empty&&!Array.isArray(g.words)))) throw Error('open field in '+file);
    const words=[...new Set(grades.flatMap(g=>g.words||[]).concat(r.joint.words))].sort();
    if (JSON.stringify(words)!==JSON.stringify(r.words.slice().sort()) || words.some(w=>!allowed.has(w))) throw Error('unclosed nine-site word in '+file);
    removed.add(r.id);
  }
  const patternIds=previous.patternIds.filter(id=>!removed.has(id));
  return {...index(patternIds.map(id=>patterns[id])),patternIds,generation:previous.generation+1,removedPatterns:[...removed].sort((a,b)=>a-b)};
}
module.exports={refine};
