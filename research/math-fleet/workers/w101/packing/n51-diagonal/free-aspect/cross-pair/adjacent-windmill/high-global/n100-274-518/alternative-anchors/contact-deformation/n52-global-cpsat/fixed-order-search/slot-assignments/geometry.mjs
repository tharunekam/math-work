export const assignmentGeometry = ()=>{
 function graph(tiles,mode=0){
  const n=tiles.length;
  const predecessors=[Array.from({length:n},()=>[]),Array.from({length:n},()=>[])];
  const orders=[0,1].map(axis=>Array.from({length:n},(_,i)=>i).sort((i,j)=>
   2*tiles[i][1+axis]+tiles[i][3+axis]-(2*tiles[j][1+axis]+tiles[j][3+axis])||i-j));
  const rank=orders.map(order=>{const arr=Array(n);order.forEach((s,i)=>arr[s]=i);return arr;});
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   const gap=[0,1].map(axis=>{
    const [a,b]=rank[axis][i]<rank[axis][j]?[i,j]:[j,i];
    return tiles[b][1+axis]-tiles[a][1+axis]-tiles[a][3+axis];
   });
   let axis;
   if(gap[0] < 0 && gap[1]>=0)axis=1;
   else if(gap[1]<0 && gap[0]>=0)axis=0;
   else if(gap[0]>=0&&gap[1]>=0){
    if(mode===1)axis=gap[0]<gap[1]?0:1;
    else if(mode===2)axis=gap[0]===0?0:gap[1]===0?1:gap[0]>gap[1]?0:1;
    else axis=gap[0]>=gap[1]?0:1;
   }else axis=gap[0]>=gap[1]?0:1;
   const [a,b]=rank[axis][i]<rank[axis][j]?[i,j]:[j,i];
   predecessors[axis][b].push(a);
  }
  return {n,orders,predecessors,mode};
 }
 function workspace(layout){
  const {n,orders,predecessors}=layout;
  const ends=[new Int16Array(n),new Int16Array(n)];
  const starts=[new Int16Array(n),new Int16Array(n)];
  const maxima=[0,0];
  function score(labels,rotation,side){
   for(let axis=0;axis<2;axis++){
    const end=ends[axis],start=starts[axis],pred=predecessors[axis];let maximum=0;
    for(const slot of orders[axis]){
     let base=0;
     for(const p of pred[slot])if(end[p]>base)base=end[p];
     start[slot]=base;end[slot]=base+labels[slot]+(axis===0?rotation[slot]:1-rotation[slot]);
     if(end[slot]>maximum)maximum=end[slot];
    }
    maxima[axis]=maximum;
   }
   const x=Math.max(0,maxima[0]-side),y=Math.max(0,maxima[1]-side);
   return (x+y)*128+Math.max(x,y)*8+Math.min(127,Math.abs(maxima[0]-maxima[1]));
  }
  function packing(labels,rotation){return labels.map((k,i)=>[k,starts[0][i],starts[1][i],k+rotation[i],k+1-rotation[i]]);}
  return {score,packing,maxima};
 }
 function search(layout,hints,side,seed,steps,initial=null){
  let rng=seed>>>0;
  function random(){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/4294967296;}
  const n=hints.length,w=workspace(layout);
  const labels=initial?initial.labels.slice():hints.map(tile=>tile[0]);
  const rotations=initial?initial.rotations.slice():hints.map(tile=>tile[3]-tile[0]);
  let value=w.score(labels,rotations,side);
  let best={score:value,dimensions:w.maxima.slice(),labels:labels.slice(),rotations:rotations.slice(),at:0};
  const original={score:value,dimensions:w.maxima.slice()};
  let accepted=0;
  let full=null;
  for(let step=1;step<=steps;step++){
   if(w.maxima[0]<=side&&w.maxima[1]<=side){full=w.packing(labels,rotations);break;}
   const type=random(),i=Math.floor(random()*n);
   let j=Math.floor(random()*(n-1));if(j>=i)j++;
   if(type>=0.28&&type<0.85){
    for(let attempt=0;attempt<5&&Math.abs(labels[i]-labels[j])>6;attempt++){j=Math.floor(random()*(n-1));if(j>=i)j++;}
   }
   let k=-1;
   if(type<0.28)rotations[i]^=1;
   else if(type<0.94){[labels[i],labels[j]]=[labels[j],labels[i]];if(type>=0.85)[rotations[i],rotations[j]]=[rotations[j],rotations[i]];}
   else{k=Math.floor(random()*n);if(k===i||k===j){step--;continue;}[labels[i],labels[j],labels[k]]=[labels[k],labels[i],labels[j]];}
   const candidate=w.score(labels,rotations,side);
   const phase=(step%20000)/20000;
   const temperature=8+170*(1-phase)**2;
   if(candidate<=value||random()<Math.exp((value-candidate)/temperature)){
    accepted++;value=candidate;
    if(candidate<best.score){best={score:value,dimensions:w.maxima.slice(),labels:labels.slice(),rotations:rotations.slice(),at:step};}
   }else{
    if(type<0.28)rotations[i]^=1;
    else if(type<0.94){[labels[i],labels[j]]=[labels[j],labels[i]];if(type>=0.85)[rotations[i],rotations[j]]=[rotations[j],rotations[i]];}
    else [labels[i],labels[j],labels[k]]=[labels[j],labels[k],labels[i]];
    // The next iteration inspects the most recent evaluated dimensions.
    // Accepted candidates at or below the target always improve and therefore cannot be rejected.
   }
   if(step%20000===0&&random()<0.7){
    for(let s=0;s<n;s++){labels[s]=best.labels[s];rotations[s]=best.rotations[s];}
    value=w.score(labels,rotations,side);
   }
  }
  w.score(best.labels,best.rotations,side);
  if(w.maxima[0]<=side&&w.maxima[1]<=side)full=w.packing(best.labels,best.rotations);
  return {seed,steps,accepted,original,best,full};
 }
 return {graph,workspace,search};
};
