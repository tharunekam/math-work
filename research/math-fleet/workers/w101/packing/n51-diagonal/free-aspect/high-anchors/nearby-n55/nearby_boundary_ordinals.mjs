// Rank the inventories on four near-complete exterior edges. Each candidate
// differs in at most 'budget' labeled widths from the observed partial edge.
export function nearbyBoundaryOrdinals(side,labels,pieces,budget=3) {
 labels=labels.slice().sort((a,b)=>a-b);const n=labels.length,largest=labels.at(-1);
 const count=Array.from({length:n+1},()=>new Float64Array(side+1));count[n][0]=1;
 for(let i=n-1;i>=0;i--){const k=labels[i];for(let w=0;w<=side;w++)
 count[i][w]=count[i+1][w]+(w>=k?count[i+1][w-k]:0)+(k!==largest&&w>k?count[i+1][w-k-1]:0);}
 function rank(row) {
  let start=0,gap=side,ord=0;
  for(const [label,width] of row){let match=false;
   for(let i=start;i<n&&!match;i++)for(const w of [labels[i],labels[i]+1]){
    if(w>gap||labels[i]===largest&&w!==largest)continue;
    if(labels[i]===label&&w===width){gap-=w;start=i+1;match=true;break;}
    ord+=count[i+1][gap-w];}
   if(!match)throw Error("invalid selected boundary");
  }if(gap||!Number.isSafeInteger(ord))throw Error("invalid boundary rank");
  return ord;
 }
 const edges=[new Map(),new Map(),new Map(),new Map()];
 for(const {k,x,y,width,height}of pieces){
  if(!y)edges[0].set(k,width);if(y+height===side)edges[1].set(k,width);
  if(!x)edges[2].set(k,height);if(x+width===side)edges[3].set(k,height);
 }
 const tried=new Map();
 for(let axis=0;axis<4;axis++){
  const old=edges[axis],chosen=[];function visit(i,gap,spent){
   if(spent>budget||gap<0||!count[i][gap])return;
   if(i===n){const ord=rank(chosen),previous=tried.get(ord);if(!previous||spent<previous.cost)tried.set(ord,{ordinal:ord,cost:spent,edge:axis});return;}
   const label=labels[i],before=old.get(label)??0;
   for(const w of label===largest?[0,label]:[0,label,label+1]){
    if(w>gap)continue;if(w)chosen.push([label,w]);visit(i+1,gap-w,spent+(before!==w));if(w)chosen.pop();}
  }visit(0,side,0);
 }
 return {possible:count[0][side],choices:[...tried.values()].sort((a,b)=>a.ordinal-b.ordinal)};
}
