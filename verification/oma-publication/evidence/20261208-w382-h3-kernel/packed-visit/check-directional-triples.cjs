function compareDirectionalTriples() {
  function patterns(site, lo, hi, positions, limit) {
    const triples = new Set();
    for (let step=1;step<=limit;step++) {
      for (const omitted of positions) {
        const first=site-omitted*step;
        const fixed=[];
        for(let t=0;t<4;t++) if(t!==omitted) fixed.push(first+t*step);
        if(fixed.every(x=>lo<=x && x<hi)) triples.add(fixed.join(","));
      }
    }
    return [...triples].sort();
  }
  function agree(full,reduced) {
    if(full.length!==reduced.length || full.some((x,i)=>x!==reduced[i])) throw Error("directional blocker differs");
    return full.length;
  }
  let leftComparisons=0,leftActiveTriples=0;
  for(let n=1;n<=22;n++) {
    for(let i=0;i<n;i++) {
      leftActiveTriples+=agree(patterns(i,n,22,[0,1,2,3],29),patterns(i,n,22,[0],7));
      leftComparisons++;
    }
  }
  let rightActiveTriples=0;
  for(let i=45;i<90;i++) rightActiveTriples+=agree(patterns(i,0,45,[0,1,2,3],29),patterns(i,0,45,[3],22));
  return {prefix_site_comparisons:leftComparisons,initial_right_site_comparisons:45,
    prefix_live_triples:leftActiveTriples,initial_right_live_triples:rightActiveTriples,
    original_triples_considered_per_query:116,descending_prefix_triples:7,initial_right_triples:22};
}
console.log(JSON.stringify(compareDirectionalTriples(),null,2));
