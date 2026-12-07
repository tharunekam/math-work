export function solveBoundedAssignments(graph,inventory,anchors,preferred,side,radius,orient,cutPool=[],limit=2000000){
 const n=graph.n;
 const choices=anchors.map(anchor=>inventory.map((label,index)=>({label,index})).filter(row=>Math.abs(row.label-anchor)<=radius).sort((a,b)=>a.label-b.label));
 const assigned=Array(n).fill(-1),values=Array(n).fill(0),ends=new Int16Array(n);
 const cuts=cutPool.map(cut=>({terms:cut.coefficients.map((weight,slot)=>[slot,weight]).filter(([,weight])=>weight),limit:cut.limit}));
 const stats={nodes:0,emptyDomain:0,minimumPath:0,weightedPath:0,orientationChecks:0,orientationBranches:0,cutExclusions:0};
 let stopped=false,solution=null;
 function visit(used){
  if(solution||stopped)return;
  if(stats.nodes>=limit){stopped=true;return;}
  stats.nodes++;
  let branch=-1,smallest=n+1,branchOptions=[];
  for(let slot=0;slot<n;slot++){
   if(assigned[slot]>=0){values[slot]=inventory[assigned[slot]];continue;}
   const options=choices[slot].filter(choice=>!((used>>>choice.index)&1));
   if(!options.length){stats.emptyDomain++;return;}
   values[slot]=options[0].label;
   if(options.length<smallest){branch=slot;smallest=options.length;branchOptions=options;}
  }
  for(let axis=0;axis<2;axis++){
   for(const i of graph.orders[axis]){
    let base=0;
    for(const j of graph.predecessors[axis][i])base=Math.max(base,ends[j]);
    ends[i]=base+values[i];
    if(ends[i]>side){stats.minimumPath++;return;}
   }
  }
  for(const cut of cuts){
   let sum=0;
   for(const [slot,weight] of cut.terms)sum+=weight*values[slot];
   if(sum>cut.limit){stats.weightedPath++;return;}
  }
  if(branch<0){
   stats.orientationChecks++;
   const verdict=orient(graph,values,side,preferred);
   stats.orientationBranches+=verdict.searchNodes;
   if(verdict.rotations)solution={labels:values.slice(),rotations:verdict.rotations};
   else stats.cutExclusions++;
   return;
  }
  for(const option of branchOptions){
   assigned[branch]=option.index;
   visit((used|(2**option.index))>>>0);
   assigned[branch]=-1;
   if(solution||stopped)return;
  }
 }
 visit(0);
 return {radius,limit,status:solution?"packing":stopped?"partial":"exhausted",stats,solution};
}

export function countBoundedLabelPermutations(labels,radius){
 const sorted=[...labels].sort((a,b)=>a-b),size=sorted.length;
 const allowed=sorted.map(center=>sorted.map((label,index)=>({label,index})).filter(row=>Math.abs(row.label-center)<=radius).map(row=>row.index));
 let current=new Map([[0,1n]]);
 for(let position=0;position<size;position++){
  let required=0;
  for(let index=0;index<size;index++)if(position+1===size||sorted[index]<sorted[position+1]-radius)required=(required|2**index)>>>0;
  const next=new Map();
  for(const [mask,count] of current){
   for(const index of allowed[position]){
    if((mask>>>index)&1)continue;
    const updated=(mask|2**index)>>>0;
    if(((updated&required)>>>0)!==required)continue;
    next.set(updated,(next.get(updated)??0n)+count);
   }
  }
  current=next;
 }
 return [...current.values()].reduce((x,y)=>x+y,0n).toString();
}

export function boundedLinearMinimum(anchors,labels,radius,coefficients){
 const order=anchors.map((value,index)=>({value,index})).sort((a,b)=>a.value-b.value),pool=[...labels].sort((a,b)=>a-b);
 let states=new Map([[0,0]]);
 for(let p=0;p<order.length;p++){
  const {value,index}=order[p],coefficient=coefficients[index];
  let required=0;
  for(let j=0;j<pool.length;j++)if(p+1===order.length||pool[j]<order[p+1].value-radius)required=(required|2**j)>>>0;
  const next=new Map();
  for(const [mask,cost] of states)for(let j=0;j<pool.length;j++){
   if(((mask>>>j)&1)||Math.abs(pool[j]-value)>radius)continue;
   const used=(mask|2**j)>>>0;if(((used&required)>>>0)!==required)continue;
   const total=cost+coefficient*pool[j];
   if(total<(next.get(used)??Infinity))next.set(used,total);
  }
  states=next;
 }
 return Math.min(...states.values());
}
