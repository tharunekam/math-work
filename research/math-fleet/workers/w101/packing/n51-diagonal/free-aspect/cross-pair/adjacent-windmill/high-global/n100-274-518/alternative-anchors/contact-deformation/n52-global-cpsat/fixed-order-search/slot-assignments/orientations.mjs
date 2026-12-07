export function solveOrientations(layout,labels,side,preferred){
 const n=labels.length,constraints=[],seen=new Set(),lower=[0,0];
 let impossible=false,enumeratedPaths=0;
 const path=[];
 for(let axis=0;axis<2&&!impossible;axis++){
  const successors=Array.from({length:n},()=>[]);
  const predecessors=layout.predecessors[axis];
  for(let i=0;i<n;i++)for(const p of predecessors[i])successors[p].push(i);
  const maximumTail=Array(n).fill(0),minimumTail=Array(n).fill(0);
  for(const i of [...layout.orders[axis]].reverse()){
   const tails=successors[i];
   maximumTail[i]=labels[i]+1+tails.reduce((s,j)=>Math.max(s,maximumTail[j]),0);
   minimumTail[i]=labels[i]+tails.reduce((s,j)=>Math.max(s,minimumTail[j]),0);
   lower[axis]=Math.max(lower[axis],minimumTail[i]);
  }
  if(lower[axis]>side){impossible=true;break;}
  function extend(i,base){
   if(base+path.length+maximumTail[i]<=side)return;
   path.push(i);
   const total=base+labels[i];
   if(!successors[i].length){
    enumeratedPaths++;
    const limit=side-total;
    const members=[...path].sort((a,b)=>a-b);
    const key=axis+":"+members.join(",");
    if(!seen.has(key)){constraints.push({axis,limit,members});seen.add(key);}
   }else for(const j of successors[i])extend(j,total);
   path.pop();
  }
  for(const i of layout.orders[axis])if(!predecessors[i].length)extend(i,0);
 }
 if(impossible)return {status:"impossible",lower,reason:"minimumPath",constraints:constraints.length,enumeratedPaths,searchNodes:0};
 let searchNodes=0;
 function visit(input){
  searchNodes++;
  const values=input.slice();
  let changed=true;
  while(changed){
   changed=false;
   for(const constraint of constraints){
    let used=0;const unknown=[];
    for(const i of constraint.members){
     if(values[i]===-1)unknown.push(i);
     else if(values[i]===1-constraint.axis)used++;
    }
    if(used>constraint.limit)return null;
    if(used===constraint.limit){
     for(const i of unknown){values[i]=constraint.axis;changed=true;}
    }
   }
  }
  let branch=-1,bestSlack=Infinity;
  for(const {axis,limit,members} of constraints){
   let used=0,count=0,first=-1;
   for(const i of members){if(values[i]===-1){count++;first=i;}else if(values[i]===1-axis)used++;}
   const slack=limit-used;
   if(count>slack&&slack<bestSlack){branch=first;bestSlack=slack;}
  }
  if(branch<0)return values.map((v,i)=>v<0?preferred[i]:v);
  for(const choice of [preferred[branch],1-preferred[branch]]){
   values[branch]=choice;
   const result=visit(values);
   if(result)return result;
  }
  return null;
 }
 const rotations=visit(Array(n).fill(-1));
 return {status:rotations?"packing":"impossible",lower,reason:rotations?"allMaximalPaths":"inconsistentOrientations",rotations,constraints:constraints.length,enumeratedPaths,searchNodes};
}
