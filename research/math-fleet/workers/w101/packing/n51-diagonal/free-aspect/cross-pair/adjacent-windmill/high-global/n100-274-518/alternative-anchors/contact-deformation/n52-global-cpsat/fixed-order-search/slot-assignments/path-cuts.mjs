export function deriveAssignmentCut(layout,labels,side){
 const n=labels.length,paths=[],path=[],seen=new Set();
 for(let axis=0;axis<2;axis++){
  const successors=Array.from({length:n},()=>[]);
  for(let i=0;i<n;i++)for(const j of layout.predecessors[axis][i])successors[j].push(i);
  const tails=Array(n).fill(0);
  for(const i of [...layout.orders[axis]].reverse())tails[i]=labels[i]+1+successors[i].reduce((m,j)=>Math.max(m,tails[j]),0);
  function extend(i,sum){
   if(sum+path.length+tails[i]<=side)return;
   path.push(i);const total=sum+labels[i];
   if(!successors[i].length){
    const key=axis+"/"+path.join(",");
    if(!seen.has(key)){seen.add(key);paths.push({axis,members:path.slice(),limit:side-total});}
   }else for(const j of successors[i])extend(j,total);
   path.pop();
  }
  for(const i of layout.orders[axis])if(!layout.predecessors[axis][i].length)extend(i,0);
 }
 const values=Array(n).fill(-1),proofs=Array(n).fill(null);
 function combination(index){
  const result=new Map([[index,1n]]),row=paths[index];
  for(const i of row.members){
   if(values[i]!==1-row.axis)continue;
   for(const [j,weight] of proofs[i])result.set(j,(result.get(j)??0n)+weight);
  }
  return result;
 }
 function cut(weights){
  const h=Array(n).fill(0n),v=Array(n).fill(0n);
  let capacity=0n;
  const witness=[];
  for(const [j,weight] of weights){
   const row=paths[j],sums=row.axis?v:h;
   for(const i of row.members)sums[i]+=weight;
   capacity+=weight*BigInt(side);
   witness.push({axis:row.axis,path:row.members,weight:weight.toString()});
  }
  const a=h.map((value,i)=>value+v[i]);
  const limit=capacity-h.reduce((sum,value,i)=>sum+(value<v[i]?value:v[i]),0n);
  const left=a.reduce((sum,c,i)=>sum+c*BigInt(labels[i]),0n);
  if(left<=limit)throw Error("Derived inequality is not violated");
  if([...a,limit].some(z=>z>BigInt(Math.floor(Number.MAX_SAFE_INTEGER/2048))))return null;
  return {coefficients:a.map(Number),limit:Number(limit),violation:Number(left-limit),witness};
 }
 let changed=true;
 while(changed){
  changed=false;
  for(let j=0;j<paths.length;j++){
   const row=paths[j];
   let forced=0;const unknown=[];
   for(const i of row.members){
    if(values[i]<0)unknown.push(i);
    else if(values[i]===1-row.axis)forced++;
   }
   if(forced>row.limit)return cut(combination(j));
   if(forced!==row.limit||!unknown.length)continue;
   const weights=combination(j);
   for(const i of unknown){values[i]=row.axis;proofs[i]=weights;changed=true;}
  }
 }
 return null;
}

export function verifyPathCut(graph,labels,side,cut){
 const counts=[Array(graph.n).fill(0n),Array(graph.n).fill(0n)];
 let total=0n;
 for(const row of cut.witness){
  const weight=BigInt(row.weight);
  if(weight<=0n||!row.path.length||![0,1].includes(row.axis))throw Error("Invalid path witness");
  for(let j=0;j<row.path.length;j++){
   const slot=row.path[j];
   if(!Number.isInteger(slot)||slot<0||slot>=graph.n)throw Error("Invalid slot");
   if(j&&!graph.predecessors[row.axis][slot].includes(row.path[j-1]))throw Error("Path does not follow a graph edge");
   counts[row.axis][slot]+=weight;
  }
  total+=weight;
 }
 const coefficients=counts[0].map((c,i)=>c+counts[1][i]);
 const limit=total*BigInt(side)-counts[0].reduce((s,h,i)=>s+(h<counts[1][i]?h:counts[1][i]),0n);
 const actual=coefficients.reduce((s,c,i)=>s+c*BigInt(labels[i]),0n);
 if(coefficients.some((c,i)=>c!==BigInt(cut.coefficients[i]))||limit!==BigInt(cut.limit)||actual<=limit||actual-limit!==BigInt(cut.violation))throw Error("Invalid universal label cut");
 return {paths:cut.witness.length,violation:Number(actual-limit)};
}
