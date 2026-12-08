const points=[[0,0],[0,1],[0,2],[1,-1],[1,0],[1,1],[1,2],[2,-1],[2,0],[2,1],[3,-1],[3,0]];
const child=points.map(([a,b])=>2*(a&1)+(b&1));
const axial=(p,q)=>{const x=p[0]-q[0],y=p[1]-q[1];return x*x+x*y+y*y;};
const result=[];
for(const n of [10,11,12]){
  const counts={cross:{},internal:{}},sizes=[0,0,0,0];
  for(let i=0;i<n;i++){sizes[child[i]]++;for(let j=0;j<i;j++){
    const z=axial(points[i],points[j]);const port=child[i]===child[j]?counts.internal:counts.cross;
    port[z]=(port[z]||0)+1;
  }}
  if(sizes.some(x=>x>3)||Object.keys(counts.internal).join(',')!=='4'||Object.keys(counts.cross).join(',')!=='1,3,7,9')
    throw Error('incorrect spectrum at '+n);
  result.push({n,sizes,counts});
}
console.log(JSON.stringify({points,child,squared_distance_scale:4,results:result},null,2));
