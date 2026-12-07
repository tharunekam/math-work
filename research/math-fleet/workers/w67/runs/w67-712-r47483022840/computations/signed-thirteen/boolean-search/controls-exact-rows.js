function checkExactRows(api, createMiniSat, cyclic) {
  function derive(arcs, chooseHole) {
    const n = arcs.length;
    const degrees = Array(n).fill(0);
    const pairs = Array.from({length:n}, () => Array(n).fill(0));
    const holes = [];
    for (let a=0;a<n;a++) for (let b=a+1;b<n;b++) for (let c=b+1;c<n;c++) {
      const vs=[a,b,c];
      const fork=vs.some(v => vs.filter(w => w!==v).every(w => arcs[v][w]));
      const hole=!fork && chooseHole(vs);
      if (hole) holes.push((1<<a)|(1<<b)|(1<<c));
      const sign=fork?0:hole?-1:1;
      for (const u of vs) {
        degrees[u]+=sign;
        for (const v of vs) if (u<v) pairs[u][v]+=sign;
      }
    }
    const pairValues=[];
    for (let u=0;u<n;u++) for (let v=u+1;v<n;v++) pairValues.push(pairs[u][v]);
    return {vertices:n, holes, signedDegrees:degrees, pinnedArcs:arcs,
      exactOutgoingDegrees:arcs.map(row => row.filter(Boolean).length),
      maximumSignedCodegree:Math.max(...pairValues)};
  }
  const results=[];
  function run(name, p, expected) {
    const r=api.runTemplate({...p,id:name},createMiniSat);
    if (r.satisfiable!==expected) throw Error("Failed exact-row control "+name);
    results.push({name,expected,actual:r.satisfiable});
  }
  const parts=[0,0,0,0,0,1,1,1,1,2,2,2,2];
  const cyclicProfile=derive(cyclic.arcMatrix, ([a,b,c]) => parts[a]===parts[b] && parts[b]===parts[c]);
  run("cyclic exact degrees and maximum signed codegree",cyclicProfile,true);
  const wrong=cyclicProfile.exactOutgoingDegrees.slice();
  wrong[0]++;
  run("wrong pinned cyclic outgoing degree",{...cyclicProfile,exactOutgoingDegrees:wrong},false);
  run("tightened cyclic signed codegree",{...cyclicProfile,maximumSignedCodegree:cyclicProfile.maximumSignedCodegree-1},false);
  run("cyclic blank four-set",{...cyclicProfile,noBlankFourSets:true},false);
  const transitive=Array.from({length:5},(_,i)=>Array.from({length:5},(_,j)=>i<j));
  run("transitive blank-free with a zero row",{...derive(transitive,()=>true),noBlankFourSets:true},true);
  const empty=Array.from({length:5},()=>Array(5).fill(false));
  run("empty orientation with all triples holes",derive(empty,()=>true),true);
  run("empty orientation fails blank-free",{...derive(empty,()=>true),noBlankFourSets:true},false);
  return results;
}
module.exports = { checkExactRows };
