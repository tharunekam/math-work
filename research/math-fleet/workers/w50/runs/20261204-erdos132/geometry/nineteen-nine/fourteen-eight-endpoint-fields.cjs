'use strict';
const {tenFields,gradeField} = require('./ten-core-seven-to-nineteen-nine.cjs');
const {reducePalette} = require('./seven-endpoint-six-distance.cjs');
const {candidates} = require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {field} = require('../../certificates/ten-core-nine/fields/fiber-identities.js');

function fourOutsiders(word,record) {
  const K=field(record.f), labels=record.lengths.map(x=>K.coefficients(x));
  if (labels.some((x,i)=>K.isZero(x)||labels.slice(0,i).some(y=>K.eq(x,y)))) {
    return {empty:'colliding endpoint labels'};
  }
  let p=1009, cell;
  for (let attempt=0; attempt<40; attempt++) {
    try { cell=candidates(word,record,p,8); break; }
    catch (error) {
      if (error.message==='bad Gram placement') return {empty:'inconsistent Gram placement'};
      if (!/degenerate template|singular modular/.test(error.message)) throw error;
      p+=100;
    }
  }
  if (!cell) return {open:'no planar reduction'};
  const allowed=new Set(cell.labels.slice(0,7));
  // Exactly ten diameter endpoints are marked. None of the other four sites
  // can create a diameter edge, either to a mark or to another outsider.
  const sites=cell.nonpins.map(b=>b.x).filter(x=>cell.pins.every(y=>allowed.has(cell.dist(x,y))));
  function search(available, chosen) {
    if (chosen.length===4) return chosen;
    for (let k=0; k<available.length; k++) {
      if (chosen.length+available.length-k<4) break;
      const i=available[k], next=available.slice(k+1).filter(j=>allowed.has(cell.dist(sites[i],sites[j])));
      const match=search(next,[...chosen,i]);
      if (match) return match;
    }
    return null;
  }
  const clique=search(sites.map((_,i)=>i),[]);
  return {p:cell.p,z:cell.z,eligibleSites:sites.length,clique,possible:clique!==null};
}

function grade(rankWord) {
  if (!/^[1-8]{45}$/.test(rankWord)||new Set(rankWord).size!==8) throw Error('ten paired endpoints must use every rank');
  const word=Array.from(rankWord,c=>Number(c)-1);
  let physical;
  try { physical=tenFields(word,true); }
  catch (error) { return {rankWord,open:error.message}; }
  if (!physical.spec) return {rankWord,...physical};
  const grades=physical.factors.map(f=>{
    const record=reducePalette(f,physical.spec.polys), extension=fourOutsiders(word,record);
    if (!extension.possible) return {f,extension};
    // Ten with eight old ranks may have calibrated outsiders. Include them all.
    return {f,extension,final:gradeField(word,record,0)};
  });
  return {rankWord,rounds:physical.rounds,rank:physical.rank,polynomial:physical.spec.f,grades};
}
module.exports={fourOutsiders,grade};
if (require.main===module) console.log(JSON.stringify(grade(process.argv[2])));
