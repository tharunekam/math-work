'use strict';
function join(L, summary, corpus, donor, fragments, stocks, population) {
  const want = summary.results[L];
  if (![32,34].includes(L) || summary.order !== 46 || summary.referenceCount !== 283 ||
      summary.earlierPlaneCount !== 597 || summary.fragments !== fragments.length ||
      stocks.length !== fragments.length || corpus.n !== 46 || corpus.L !== L ||
      corpus.population !== population || want.population !== population ||
      corpus.bank !== 408 || want.initial !== corpus.unique || donor.domain !== corpus.unique ||
      donor.n !== 46 || donor.L !== L || !want.strict) throw Error('incompatible corpus at '+L);
  const size=corpus.unique,fee=BigInt(L)*1000000000n,units=256n*46n*46n;
  let covered=0n, references=0;
  for (let i=0;i<fragments.length;i++) {
    const r=stocks[i][L],s=fragments[i];
    if (s.at!==references || !Number.isSafeInteger(s.count) || s.count<=0 ||
        r.count!==size || r.threshold!==Number(fee/units) || r.margins.length!==s.count ||
        typeof r.mask!=='string' || !/^[0-9a-f]+$/.test(r.mask)) throw Error('fragment '+i);
    for(const [n,min] of r.margins) if (!Number.isSafeInteger(n)||n<0||n>size ||
       (n===0 ? min!==null : !Number.isSafeInteger(min)||BigInt(min)*units<=fee)) throw Error('fee');
    covered |= BigInt('0x'+r.mask); references+=s.count;
  }
  if (references!==summary.referenceCount || covered>>BigInt(size)) throw Error('mask domain');
  const earlier = donor.remaining;
  if (!Array.isArray(earlier) || earlier.length!==want.earlierDonorsLeave ||
      earlier.some((v,i)=>!Number.isSafeInteger(v)||v<0||v>=size||(i>0&&earlier[i-1]>=v)))
    throw Error('donor survivors');
  let missing=0;
  for (let i=0;i<size;i++) if (((covered>>BigInt(i))&1n)===0n) ++missing;
  if(missing!==want.newPlanesLeave || earlier.some(i=>((covered>>BigInt(i))&1n)===0n) ||
     !Array.isArray(want.intersection)||want.intersection.length) throw Error('unproved word '+L);
  return {L,population,terminal:size,earlierSurvivors:earlier.length,newSurvivors:missing,unresolved:0};
}
module.exports={join};
