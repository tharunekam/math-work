// For a large compatible catalogue, generate only boards containing a
// mandatory tile. A raw seed can generate that tile only through one of
// its ancestors in the strictly decreasing replacement relation.
export function inverseLabelAncestors(rules,maximum=320) {
  const children=Array.from({length:maximum+1},()=>[]);
  for(const [p,h] of rules)children[p].push(BigInt("0x"+h));
  const masks=Array.from({length:maximum+1},()=>0n);
  for(let k=1;k<=maximum;k++){
    const bit=1n<<BigInt(k-1);
    masks[k]=bit;
    for(let p=k+1;p<=maximum;p++){
      if(children[p].some(s=>s&masks[k]))masks[k]|=1n<<BigInt(p-1);
    }
  }
  return masks;
}
export function solveByAncestry(index,buildFamily,solveExpanded,ancestors,initial,minimum,maximum,options={}) {
  const full=(1n<<BigInt(maximum))-1n,trail=[],seen=new Set;
  const stats={states:0,fullClosures:0,pivotClosures:0,seedTests:0,generatedStates:0,coverComparisons:0};
  let verdict="excluded",result=null;
  function visit(used) {
    if(seen.has(used))return false;
    if(stats.states>=(options.maxStates??30000)){verdict="partial";return false;}
    stats.states++;
    const n=Math.max(minimum,used.toString(2).length),mandatory=((1n<<BigInt(n))-1n)&~used;
    if(!mandatory&&trail.length){result={n,boards:[...trail]};return true;}
    const allowed=full^used,q=index.filter(allowed);
    if(q.survivors.length<=(options.smallClosure??10000)||!mandatory){
      stats.fullClosures++;
      const cl=buildFamily(q.survivors,allowed,q.eligible);
      stats.generatedStates+=cl.visited;
      const answer=solveExpanded(cl.positive,used,minimum,maximum,options.comparisonBudget??5000000);
      stats.coverComparisons+=answer.comparisons;
      if(answer.status==="witness"){
        result={n:answer.n,boards:[...trail,...answer.chosen.map(h=>cl.recipe(BigInt("0x"+h)))]};return true;
      }
      if(answer.status==="partial")verdict="partial";
      else seen.add(used);
      return false;
    }
    let candidates=null,pivot=0n,pivotTrials=0;
    for(let k=n;k>0&&pivotTrials<(options.pivotTrials??6);k--){
      const b=1n<<BigInt(k-1);if(!(mandatory&b))continue;pivotTrials++;
      const eligible=[];
      for(const m of q.survivors){
        stats.seedTests++;
        if(m&ancestors[k]){eligible.push(m);if(candidates&&eligible.length>=candidates.length)break;}
      }
      if(!eligible.length){seen.add(used);return false;}
      if(!candidates||eligible.length<candidates.length){candidates=eligible;pivot=b;}
    }
    const cl=buildFamily(candidates,allowed,q.eligible);
    stats.pivotClosures++;stats.generatedStates+=cl.visited;
    let anyLimited=false;
    for(const m of cl.positive){
      if(!(m&pivot))continue;
      trail.push(cl.recipe(m));
      if(visit(used|m))return true;
      trail.pop();
      if(verdict==="partial")anyLimited=true;
      if(stats.states>=(options.maxStates??30000))return false;
    }
    if(!anyLimited)seen.add(used);
    return false;
  }
  const ok=visit(initial);
  return {status:ok?"witness":verdict,...stats,...(result??{})};
}
