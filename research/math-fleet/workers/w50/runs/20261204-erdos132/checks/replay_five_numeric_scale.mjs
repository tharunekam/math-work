// The old squared lengths are represented as integers divided by 2.
// The new squared lengths use exact coordinates (a,b) for a+b*sqrt(2).
const a = [[0,1,1,0,0],[1,0,4,2,0],[1,4,0,0,2],[0,2,0,0,0],[0,0,2,0,0]];
const b = [[0,0,0,1,1],[0,0,0,0,2],[0,0,0,2,0],[1,0,2,0,4],[1,2,0,4,0]];
const old = new Map(), edges = [];
for (let i=0;i<5;i++) for(let j=i+1;j<5;j++){
  const old2=2*a[i][j]+3*b[i][j], mark=b[i][j]>0, newSquared=[a[i][j],b[i][j]];
  if(old2<=0||newSquared[0]+newSquared[1]<=0) throw Error('collapsed site');
  if(old.has(old2)&&old.get(old2).marked!==mark) throw Error('equal measured length carries two labels');
  const row=old.get(old2)??{marked:mark,count:0};row.count++;old.set(old2,row);
  if(mark? newSquared[0]!==0||3*newSquared[1]!==old2:2*newSquared[0]!==old2||newSquared[1]!==0)
    throw Error('squared scaling failed');
  edges.push({i,j,old_numerator_over_two:old2,new_rational_part:newSquared[0],new_sqrt_two_part:newSquared[1],marked:mark});
}
if(edges.length!==10||old.size!==6||edges.filter(e=>e.marked).length!==5)throw Error('invalid census');
const result={passed:true,original_parameter:'3/2',new_parameter:'sqrt(2)',marked_multiplier:'2*sqrt(2)/3',
  squared_distance_fields:['Q','Q(sqrt(2))'],old_spectrum:[...old].sort((a,b)=>a[0]-b[0]).map(([d,v])=>({numerator_over_two:d,...v})),edges};
console.log(JSON.stringify(result,null,2));
