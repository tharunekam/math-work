function dyadicFiniteGeometry(){
  const edges=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
  const triangles=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]], types={};
  let triangleFree=0,max=0;
  for(let mask=0;mask<64;mask++){
    const e=(i,j)=>Number(Boolean(mask & (1<<edges.findIndex(p=>p[0]===Math.min(i,j)&&p[1]===Math.max(i,j)))));
    const avoids=c=>triangles.every(([i,j,k])=>e(i,j)!==c||e(i,k)!==c||e(j,k)!==c);
    const red=edges.reduce((s,[i,j])=>s+e(i,j),0);
    if(avoids(1)){triangleFree++;max=Math.max(max,red)}
    if(!avoids(0)||!avoids(1))continue;
    const deg=[0,1,2,3].map(i=>[0,1,2,3].filter(j=>i!==j&&e(i,j)).length).sort().join('');
    const name={'1111':'matching','1122':'path','2222':'cycle'}[deg];
    if(!name)throw Error('unexpected transversal');
    types[name]=(types[name]||0)+1;
  }
  const totals=[];
  for(let k=1;k<=4;k++){
    let maxDegree=0,worst=0,rich=0;
    for(let m=0;m<(1<<k);m++){
      const sizes=Array.from({length:k},(_,j)=>1+((m>>j)&1));
      const n=sizes.reduce((x,y)=>x+y,0);
      const E=sizes.reduce((s,v,i)=>s+v*sizes.slice(i+1).reduce((x,y)=>x+y,0),0);
      maxDegree=Math.max(maxDegree,...sizes.map(v=>n-v));
      worst=Math.max(worst,E-2*n);if(E>2*n)rich++;
    }
    totals.push({children:k,maxDegree,positiveSurplusOverTwiceSites:worst,richSizeAssignments:rich});
  }
  if(max!==4||Object.values(types).reduce((x,y)=>x+y,0)!==18||totals.slice(0,3).some(x=>x.richSizeAssignments))throw Error('failed');
  return {singleColorTriangleFreeMasks:triangleFree,largestEdgeCount:max,twoColorTriangleFreeShapes:types,childPartitions:totals};
}
console.log(JSON.stringify(dyadicFiniteGeometry(), null, 2));
