function incrementalWeightedEightReplay() {
  const edges=[];
  const edgeIndex=Array.from({length:8},()=>Array(8).fill(-1));
  for(let a=0;a<8;a++)for(let b=a+1;b<8;b++){
    edgeIndex[a][b]=edgeIndex[b][a]=edges.length;
    edges.push([a,b]);
  }
  const triples=[],quadruples=[];
  for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)for(let c=b+1;c<8;c++)triples.push([a,b,c]);
  for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)for(let c=b+1;c<8;c++)for(let d=c+1;d<8;d++)quadruples.push([a,b,c,d]);
  const edgeTriples=edges.map(()=>[]),tripleQuads=triples.map(()=>[]);
  for(let t=0;t<triples.length;t++){
    const vertices=triples[t];
    for(let a=0;a<3;a++)for(let b=a+1;b<3;b++)edgeTriples[edgeIndex[vertices[a]][vertices[b]]].push(t);
    for(let q=0;q<quadruples.length;q++)if(vertices.every(v=>quadruples[q].includes(v)))tripleQuads[t].push(q);
  }
  const hitCount=new Uint8Array(56),unhitCount=new Uint8Array(70).fill(4);
  let allowed=0,forced=0;
  function update(edge,direction){
    for(const triple of edgeTriples[edge]){
      if(direction===1){
        if(hitCount[triple]++===0){
          allowed++;
          for(const quad of tripleQuads[triple])if(--unhitCount[quad]===0)forced++;
        }
      }else if(--hitCount[triple]===0){
        allowed--;
        for(const quad of tripleQuads[triple])if(unhitCount[quad]++===0)forced--;
      }
    }
  }
  const results=[];
  for(let target=4;target<=7;target++){
    let count=0,maximum=-Infinity,violations=0,threshold117Violations=0;
    const histogram={};
    function visit(start,remaining){
      if(remaining===0){
        const upper=allowed-Math.ceil(forced/5);
        const value=upper+4*(28-target);
        maximum=Math.max(maximum,value);
        violations+=value>118;
        threshold117Violations+=value>117;
        count++;
        const key=allowed+","+forced;
        histogram[key]=(histogram[key]||0)+1;
        return;
      }
      for(let edge=start;edge<=28-remaining;edge++){
        update(edge,1);visit(edge+1,remaining-1);update(edge,-1);
      }
    }
    visit(0,target);
    if(allowed!==0||forced!==0||hitCount.some(x=>x!==0)||unhitCount.some(x=>x!==4))throw Error("state restoration failed");
    results.push({missing_edges:target,graphs:count,maximum,violations,threshold117Violations,histogram});
  }
  const expectedCounts=[20475,98280,376740,1184040],expectedMaxima=[118,118,118,117];
  for(let i=0;i<4;i++){
    if(results[i].graphs!==expectedCounts[i]||results[i].maximum!==expectedMaxima[i]||results[i].violations!==0)throw Error("census control failed");
  }
  return {method:"Recursive fixed-size edge selections with incremental triple-hit and quadruple-unhit counts",results};
}
console.log(JSON.stringify(incrementalWeightedEightReplay(),null,2));
