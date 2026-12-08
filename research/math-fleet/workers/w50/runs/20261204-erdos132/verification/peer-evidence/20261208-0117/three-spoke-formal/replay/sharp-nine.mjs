// Exact integer replay for the normalized triangular-lattice nine-site example.
const points=[[0,0],[2,0],[0,2],[-1,1],[-1,2],[0,1],[1,-1],[1,0],[1,1],[1,2],[-1,0]];
const child=[0,0,0,1,2,3,1,2,1];
const axial=(p,q)=>{const x=p[0]-q[0], y=p[1]-q[1]; return x*x+x*y+y*y;};
const pairCounts={},internal={},cross={},squares=[];
for(let i=0;i<points.length;i++){
  let row=[];for(let j=0;j<points.length;j++){
    const w=axial(points[i],points[j]);row.push(w);
    if(i===j&&w!==0 || i!==j&&(w<1||w>12))throw Error('invalid separation');
    if(i<j){pairCounts[w]=(pairCounts[w]||0)+1;
      if(j<child.length){const counts=child[i]===child[j]?internal:cross;counts[w]=(counts[w]||0)+1;}}
  }squares.push(row);
}
const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
const bins=[0,1,2,3].map(k=>child.filter(v=>v===k).length);
if(!same(bins,[3,3,2,1]) || !same(internal,{'4':7}) ||
 !same(cross,{'1':16,'3':9,'7':4}) || squares[9][10]!==12)throw Error('bad profile');
const result={scale:'four times Euclidean squared distance',points,child,child_sizes:bins,diameter_indices:[9,10],ambient_pairs:pairCounts,cell_internal_pairs:internal,cell_cross_pairs:cross,squares};
console.log(JSON.stringify(result,null,2));
