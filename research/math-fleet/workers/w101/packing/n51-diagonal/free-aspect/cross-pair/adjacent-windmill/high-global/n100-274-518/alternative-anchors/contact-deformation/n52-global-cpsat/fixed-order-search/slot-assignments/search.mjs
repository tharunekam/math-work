export function enumerateNeighborhood(factory,layout,hints,side,initial,beamWidth=8,iterations=3){
 const engine=factory.workspace(layout);
 const startLabels=initial?.labels??hints.map(tile=>tile[0]);
 const startRotations=initial?.rotations??hints.map(tile=>tile[3]-tile[0]);
 const originalScore=engine.score(startLabels,startRotations,side);
 const original={labels:startLabels.slice(),rotations:startRotations.slice(),score:originalScore,dimensions:engine.maxima.slice()};
 let beam=[original],best=original,evaluations=0,full=null;
 const visited=new Set();
 function signature(labels,rotations){return String.fromCharCode(...labels.map((label,slot)=>2*label+rotations[slot]));}
 visited.add(signature(startLabels,startRotations));
 const levels=[];
 for(let depth=1;depth<=iterations&&!full;depth++){
  const next=[];
  function consider(labels,rotations){
   const score=engine.score(labels,rotations,side);evaluations++;
   if(engine.maxima[0]<=side&&engine.maxima[1]<=side){full=engine.packing(labels,rotations);best={labels:labels.slice(),rotations:rotations.slice(),score,dimensions:engine.maxima.slice()};return;}
   if(next.length>=beamWidth&&score>next.at(-1).score)return;
   const key=signature(labels,rotations);
   if(visited.has(key))return;
   visited.add(key);
   const tie=key.split("").reduce((hash,ch)=>(Math.imul(hash,16777619)^ch.charCodeAt(0))>>>0,2166136261);
   const candidate={labels:labels.slice(),rotations:rotations.slice(),score,dimensions:engine.maxima.slice(),tie};
   if(score<best.score)best=candidate;
   next.push(candidate);next.sort((a,b)=>a.score-b.score||a.tie-b.tie);if(next.length>beamWidth)next.pop();
  }
  for(const state of beam){
   const labels=state.labels.slice(),rotations=state.rotations.slice();
   for(let i=0;i<labels.length&&!full;i++){
    rotations[i]^=1;consider(labels,rotations);rotations[i]^=1;
    for(let j=i+1;j<labels.length&&!full;j++){
     [labels[i],labels[j]]=[labels[j],labels[i]];
     const ri=rotations[i],rj=rotations[j];
     for(let a=0;a<=1&&!full;a++)for(let b=0;b<=1&&!full;b++){rotations[i]=a;rotations[j]=b;consider(labels,rotations);}
     rotations[i]=ri;rotations[j]=rj;
     [labels[i],labels[j]]=[labels[j],labels[i]];
    }
   }
   if(full)break;
  }
  levels.push({depth,evaluations,bestScore:best.score,beam:next.length});
  beam=next;if(!beam.length)break;
 }
 return {original,best,full,levels,evaluations};
}

export function searchAssignments(factory,orient,layout,hints,side,seed,steps,initial=null){
 const labels=initial?initial.slice():hints.map(t=>t[0]);
 const preferred=hints.map(t=>t[3]-t[0]),n=labels.length;
 const ends=[new Int16Array(n),new Int16Array(n)],maxima=[0,0],w=factory.workspace(layout);
 const baseLabel=labels.slice();
 let rng=seed>>>0;
 const random=()=>{rng=(Math.imul(1664525,rng)+1013904223)>>>0;return rng/4294967296;};
 let verdicts=0,branches=0,full=null,best=null,accepted=0,feasibleMinima=0;
 const tried=new Set();
 function evaluate(){
  let pressure=0;
  for(let axis=0;axis<2;axis++){
   const end=ends[axis];let m=0;
   for(const i of layout.orders[axis]){
    let start=0;
    for(const j of layout.predecessors[axis][i])start=Math.max(start,end[j]);
    end[i]=start+labels[i];m=Math.max(m,end[i]);
   }
   maxima[axis]=m;
   for(let i=0;i<n;i++)pressure+=Math.max(0,end[i]-(side-6))**2;
  }
  let penalty=0;
  const over=maxima.map(m=>Math.max(0,m-side));
  if(over[0]+over[1]===0){
   feasibleMinima++;
   const key=String.fromCharCode(...labels);
   if(!tried.has(key)){
    tried.add(key);verdicts++;
    const verdict=orient(layout,labels,side,preferred);
    branches+=verdict.searchNodes;
    if(verdict.rotations){
     w.score(labels,verdict.rotations,side);
     full=w.packing(labels,verdict.rotations);
    }
   }
   // Exact-infeasible arrangements stay available for nearby label exchanges.
   penalty=full?0:1;
  }
  return 2400*(over[0]+over[1])+200*Math.max(...over)+pressure+penalty;
 }
 let value=evaluate();
 best={score:value,labels:labels.slice(),dimensions:maxima.slice(),at:0};
 for(let step=1;step<=steps&&!full;step++){
  const i=Math.floor(random()*n),type=random();
  let j=Math.floor(random()*(n-1));if(j>=i)j++;
  for(let attempt=0;attempt<6&&type<0.80&&Math.abs(labels[i]-labels[j])>5;attempt++){j=Math.floor(random()*(n-1));if(j>=i)j++;}
  let k=-1;
  if(type<0.95)[labels[i],labels[j]]=[labels[j],labels[i]];
  else{
   k=Math.floor(random()*n);if(k===i||k===j){step--;continue;}
   [labels[i],labels[j],labels[k]]=[labels[k],labels[i],labels[j]];
  }
  const v=evaluate(),phase=(step%25000)/25000;
  const temperature=20+(3000+500*(Math.floor(step/25000)%4))*(1-phase)**2;
  if(full||v<=value||random()<Math.exp((value-v)/temperature)){
   value=v;accepted++;
   if(value<best.score||full)best={score:value,labels:labels.slice(),dimensions:maxima.slice(),at:step};
  }else if(k<0)[labels[i],labels[j]]=[labels[j],labels[i]];
  else [labels[i],labels[j],labels[k]]=[labels[j],labels[k],labels[i]];
  if(step%25000===0&&!full){
   const reset=random()<0.83?best.labels:baseLabel;
   for(let s=0;s<n;s++)labels[s]=reset[s];
   value=evaluate();
  }
 }
 return {seed,steps,accepted,best,feasibleMinima,exactOrientationChecks:verdicts,orientationSearchNodes:branches,full};
}

export function searchWithCuts(factory,orient,deriveCut,layout,hints,side,seed,steps,initial=null,priorCuts=[]){
 const labels=initial?initial.slice():hints.map(t=>t[0]);
 const preferred=hints.map(t=>t[3]-t[0]),n=labels.length;
 const ends=[new Int16Array(n),new Int16Array(n)],maxima=[0,0],w=factory.workspace(layout);
 const baseLabel=labels.slice();
 let rng=seed>>>0;
 const random=()=>{rng=(Math.imul(1664525,rng)+1013904223)>>>0;return rng/4294967296;};
 let verdicts=0,branches=0,full=null,best=null,accepted=0,feasibleMinima=0;
 const tried=new Set();
 const cuts=priorCuts.map(cut=>{
  const terms=cut.coefficients.map((weight,i)=>[i,weight]).filter(([,weight])=>weight>0);
  return {terms,limit:cut.limit,scale:Math.max(...terms.map(pair=>pair[1]))};
 });
 const discoveries=[],known=new Set(priorCuts.map(c=>c.coefficients.join(",")+"/"+c.limit));
 let cutRejections=0;
 function evaluate(){
  let pressure=0;
  for(let axis=0;axis<2;axis++){
   const end=ends[axis];let m=0;
   for(const i of layout.orders[axis]){
    let start=0;
    for(const j of layout.predecessors[axis][i])start=Math.max(start,end[j]);
    end[i]=start+labels[i];m=Math.max(m,end[i]);
   }
   maxima[axis]=m;
   for(let i=0;i<n;i++)pressure+=Math.max(0,end[i]-(side-6))**2;
  }
  let penalty=0;
  let sumViolations=0,maxViolation=0;
  for(const row of cuts){
   let excess=-row.limit;
   for(const [slot,weight] of row.terms)excess+=weight*labels[slot];
   if(excess>0){
    const scaled=excess/row.scale;
    sumViolations+=scaled;
    maxViolation=Math.max(maxViolation,scaled);
   }
  }
  const over=maxima.map(m=>Math.max(0,m-side));
  if(over[0]+over[1]===0){
   feasibleMinima++;
   const key=String.fromCharCode(...labels);
   if(maxViolation>0)cutRejections++;
   else if(!tried.has(key)){
    tried.add(key);verdicts++;
    const verdict=orient(layout,labels,side,preferred);
    branches+=verdict.searchNodes;
    if(verdict.rotations){
     w.score(labels,verdict.rotations,side);
     full=w.packing(labels,verdict.rotations);
    }else if(discoveries.length<128){
     const cut=deriveCut(layout,labels,side);
     if(cut){const key=cut.coefficients.join(",")+"/"+cut.limit;
      if(!known.has(key)){known.add(key);discoveries.push({...cut,example:labels.slice()});}}
    }
   }
   // Exact-infeasible arrangements stay available for nearby label exchanges.
   penalty=full?0:1;
  }
  return 2400*(over[0]+over[1])+200*Math.max(...over)+pressure+penalty+2200*maxViolation+55*sumViolations;
 }
 let value=evaluate();
 best={score:value,labels:labels.slice(),dimensions:maxima.slice(),at:0};
 for(let step=1;step<=steps&&!full;step++){
  const i=Math.floor(random()*n),type=random();
  let j=Math.floor(random()*(n-1));if(j>=i)j++;
  for(let attempt=0;attempt<6&&type<0.80&&Math.abs(labels[i]-labels[j])>5;attempt++){j=Math.floor(random()*(n-1));if(j>=i)j++;}
  let k=-1;
  if(type<0.95)[labels[i],labels[j]]=[labels[j],labels[i]];
  else{
   k=Math.floor(random()*n);if(k===i||k===j){step--;continue;}
   [labels[i],labels[j],labels[k]]=[labels[k],labels[i],labels[j]];
  }
  const v=evaluate(),phase=(step%25000)/25000;
  const temperature=20+(3000+500*(Math.floor(step/25000)%4))*(1-phase)**2;
  if(full||v<=value||random()<Math.exp((value-v)/temperature)){
   value=v;accepted++;
   if(value<best.score||full)best={score:value,labels:labels.slice(),dimensions:maxima.slice(),at:step};
  }else if(k<0)[labels[i],labels[j]]=[labels[j],labels[i]];
  else [labels[i],labels[j],labels[k]]=[labels[j],labels[k],labels[i]];
  if(step%25000===0&&!full){
   const reset=random()<0.83?best.labels:baseLabel;
   for(let s=0;s<n;s++)labels[s]=reset[s];
   value=evaluate();
  }
 }
 return {seed,steps,accepted,best,feasibleMinima,exactOrientationChecks:verdicts,orientationSearchNodes:branches,cutRejections,discoveries,full};
}
