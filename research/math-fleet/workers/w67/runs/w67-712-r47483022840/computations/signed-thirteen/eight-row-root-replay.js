function independentWeightedEightReplay() {
  const edgeIndex = Array.from({length:8}, () => Array(8).fill(-1));
  let edgeCount = 0;
  for (let a=0;a<8;a++) for (let b=a+1;b<8;b++) edgeIndex[a][b]=edgeIndex[b][a]=edgeCount++;
  const triples=[], quadruples=[];
  const tripleMask=(a,b,c)=>(1<<edgeIndex[a][b])|(1<<edgeIndex[a][c])|(1<<edgeIndex[b][c]);
  for (let a=0;a<8;a++) for (let b=a+1;b<8;b++) for (let c=b+1;c<8;c++) triples.push(tripleMask(a,b,c));
  for (let a=0;a<8;a++) for (let b=a+1;b<8;b++) for (let c=b+1;c<8;c++) for (let d=c+1;d<8;d++) quadruples.push([tripleMask(a,b,c),tripleMask(a,b,d),tripleMask(a,c,d),tripleMask(b,c,d)]);
  const results=[];
  for (let missingEdges=4;missingEdges<=7;missingEdges++) {
    let count=0, maximum=-Infinity, violations=0;
    const histogram={};
    let word=(1<<missingEdges)-1;
    while (word<(1<<28)) {
      let allowed=0, forced=0;
      for (const triple of triples) if (word&triple) allowed++;
      for (const quad of quadruples) if (quad.every(triple=>(word&triple)!==0)) forced++;
      const ordinaryUpper=allowed-Math.ceil(forced/5);
      const value=ordinaryUpper+4*(28-missingEdges);
      maximum=Math.max(maximum,value);
      violations+=value>118;
      count++;
      const key=allowed+','+forced;
      histogram[key]=(histogram[key]||0)+1;
      const lowest=word&-word, carry=word+lowest;
      word=carry|Math.floor(((carry^word)>>>2)/lowest);
    }
    results.push({missing_edges:missingEdges,graphs:count,maximum,violations,histogram});
  }
  return {method:'Direct intersection of56 triples and70 quadruples; fixed-popcount mask traversal',results};
}
console.log(JSON.stringify(independentWeightedEightReplay(),null,2));
