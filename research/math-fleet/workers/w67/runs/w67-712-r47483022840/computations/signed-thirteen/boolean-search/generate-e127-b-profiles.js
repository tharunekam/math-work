function canonicalProfiles() {
  const triples=[];
  for (const a of [2,4,5]) for (const b of [2,4,5]) for (const c of [2,4,5]) {
    if (a<=b && b<=c) triples.push([a,b,c]);
  }
  const out=[];
  for (const isolated of triples) {
    for (let i=0;i<triples.length;i++) for (let j=i;j<triples.length;j++) {
      for (let k=j;k<triples.length;k++) {
        const d=[...isolated,...triples[i],...triples[j],...triples[k]];
        if (d.filter(x=>x===2).length!==2 || d.filter(x=>x===4).length!==3) continue;
        out.push({id:"e127-b-"+String(out.length).padStart(2,"0"),vertices:12,
          holes:[56,448,3584],signedDegrees:Array(12).fill(31),maximumRow:5,
          exactOutgoingDegrees:d,maximumSignedCodegree:6,useSourceSetBound:true,
          useMaximalityCuts:true,tiltCoefficient:4,hereditaryStarThreshold:3,noBlankFourSets:true});
      }
    }
  }
  return out;
}
module.exports={canonicalProfiles};
