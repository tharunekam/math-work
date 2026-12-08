// The finite rank-labeled trees below test the successor recurrence literally.
// Counts use finite thresholds >=2; small-set invariance in the paper uses infinite cardinals.
function checkPruning() {
  const out={realizationTrees:0,realizationVertices:0,rankStageChecks:0,thresholdChecks:0,
    boundedSubdivisions:0,forests:0,inducedVertexStageComparisons:0,saturationCrossChecks:0};
  function emptyGraph(n) { return Array.from({length:n},()=>[]); }
  function add(g,u,v) { g[u].push(v);g[v].push(u); }
  function layers(g,k,initial=null) {
    let alive=initial?initial.slice():g.map(()=>true), stages=[alive];
    while(true) {
      const next=alive.map((on,v)=>on&&g[v].reduce((n,w)=>n+Number(alive[w]),0)>=k);
      if(next.every((b,v)=>b===alive[v])) return stages;
      stages.push(next); alive=next;
    }
  }
  function at(history,i) {return history[Math.min(i,history.length-1)];}
  for(let mult=2;mult<=6;mult++) {
    for(let height=0;height<=(mult<=3?6:4);height++) {
      const g=[],label=[];
      function vertex(rank,parent) {
        const id=g.length;g.push([]);label.push(rank);
        if(parent!==null) add(g,id,parent);
        for(let i=0;i<rank;i++) for(let j=0;j<mult;j++) vertex(i,id);
      }
      vertex(height,null);out.realizationTrees++;out.realizationVertices+=g.length;
      for(let k=2;k<=mult;k++) {
        const history=layers(g,k);out.thresholdChecks++;
        if(history.length!==height+2) throw Error('wrong exhaustion ordinal');
        for(let i=0;i<=height+1;i++) for(let v=0;v<g.length;v++){
          if(at(history,i)[v] !== (label[v]>=i)) throw Error('wrong labeled derivative');
          out.rankStageChecks++;
        }
        if(k>=3&&height>0) {
          const subdiv=emptyGraph(g.length);
          for(let v=0;v<g.length;v++) for(const w of g[v]) if(v<w) {
            const u=subdiv.length;subdiv.push([]);add(subdiv,v,u);add(subdiv,u,w);
          }
          if(layers(subdiv,k).length!==3) throw Error('subdivision did not empty at stage two');
          out.boundedSubdivisions++;
        }
      }
    }
  }
  // All increasing-parent forest encodings through eight vertices, not just the regular examples.
  for(let n=1;n<=8;n++) {
    const parent=Array(n).fill(-1);
    function enumerate(i) {
      if(i<n) {for(let p=-1;p<i;p++){parent[i]=p;enumerate(i+1);}return;}
      const g=emptyGraph(n);for(let v=0;v<n;v++) if(parent[v]>=0) add(g,v,parent[v]);
      const components=parent.map((_,v)=>{while(parent[v]>=0)v=parent[v];return v;});
      out.forests++;
      for(let k=2;k<=4;k++) {
        const history=layers(g,k);
        // Event-driven pruning assigns exactly the same first absent stage as synchronous pruning.
        const degree=g.map(x=>x.length),death=Array(n).fill(0),q=[];
        for(let v=0;v<n;v++) if(degree[v]<k){q.push(v);death[v]=1;}
        for(let j=0;j<q.length;j++) {
          const v=q[j];
          for(const w of g[v]) if(!death[w]&&--degree[w]<k){death[w]=death[v]+1;q.push(w);}
        }
        for(let v=0;v<n;v++) {
          if(!death[v]||!at(history,death[v]-1)[v]||at(history,death[v])[v]) throw Error('queue mismatch');
          out.saturationCrossChecks++;
        }
        for(const root of new Set(components)) {
          const inside=components.map(c=>c===root),sub=layers(g,k,inside);
          for(let j=0;j<history.length;j++) for(let v=0;v<n;v++) if(inside[v]){
            if(at(history,j)[v]!==at(sub,j)[v]) throw Error('component locality');
            out.inducedVertexStageComparisons++;
          }
        }
      }
    }
    enumerate(0);
  }
  return out;
}
console.log(JSON.stringify(checkPruning(),null,2));
