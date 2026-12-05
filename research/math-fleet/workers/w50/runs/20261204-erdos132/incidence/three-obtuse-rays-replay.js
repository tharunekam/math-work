function replay() {
  const charts=[[[5,0],[-3,4],[-3,-4]],[[13,0],[-5,12],[-12,-5]],[[5,0],[0,5],[-5,0]]];
  const result=[];
  for(const rays of charts){
    const dot=(a,b)=>a[0]*b[0]+a[1]*b[1];
    for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(dot(rays[i],rays[j])>0||dot(rays[i],rays[i])!==dot(rays[j],rays[j]))throw Error("invalid chart");
    const points=[{x:0,y:0,r:0,s:0}];
    for(let s=0;s<3;s++)for(let r=1;r<=5;r++)points.push({x:r*rays[s][0],y:r*rays[s][1],r,s});
    const dist=(p,q)=>(p.x-q.x)**2+(p.y-q.y)**2;
    const bit=(i,j)=>i===0?+(j===1):+(j===0);
    const slots=(i,j)=>{const a=points[i],b=points[j];return a.s===b.s?(a.r<b.r?[[j,1],[j,0]]:[[i,0],[i,1]]):[[i,bit(a.s,b.s)],[j,bit(b.s,a.s)]]};
    const edges=[];for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++)edges.push({i,j,d:dist(points[i],points[j]),slots:slots(i,j)});
    let subsets=0,pairs=0,pins=0,minimumSlack=Infinity;
    for(let mask=1;mask<(1<<points.length);mask++){
      const ids=[];for(let i=0;i<points.length;i++)if(mask&(1<<i))ids.push(i);
      const n=ids.length;if(n<2)continue;
      subsets++;
      const counts=new Map(),charges=new Set();
      for(const e of edges)if((mask&(1<<e.i))&&(mask&(1<<e.j))){
        pairs++;counts.set(e.d,(counts.get(e.d)||0)+1);
        for(const [i,b] of e.slots){const key=e.d+":"+i+":"+b;if(charges.has(key))throw Error("charge collision");charges.add(key)}
      }
      let rare=0;for(const c of counts.values()){if(c>n)throw Error("popular length");rare++}
      const p=ids.reduce((i,j)=>points[j].r>points[i].r?j:i);
      const pinned=new Map();for(const j of ids)if(j!==p){pins++;const d=dist(points[p],points[j]);pinned.set(d,(pinned.get(d)||0)+1)}
      for(const c of pinned.values())if(c>2)throw Error("pin multiplicity");
      if(2*rare<n-1)throw Error("growth bound");
      minimumSlack=Math.min(minimumSlack,2*rare-(n-1));
    }
    result.push({rays,sites:points.length,subsets,pairs,pins,minimumSlack});
  }
  return {status:"exact computational replay, not a Lean proof",charts:result,totals:{subsets:result.reduce((a,b)=>a+b.subsets,0),pairs:result.reduce((a,b)=>a+b.pairs,0),pins:result.reduce((a,b)=>a+b.pins,0)}};
}
console.log(JSON.stringify(replay(),null,2));
