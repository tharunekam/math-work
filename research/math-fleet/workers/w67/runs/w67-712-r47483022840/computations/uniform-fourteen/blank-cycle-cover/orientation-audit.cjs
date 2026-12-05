function auditCharacterization(n){
  const pairs=[],indices=Array.from({length:n},()=>Array(n).fill(-1)),test=[];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){indices[a][b]=indices[b][a]=pairs.length;pairs.push([a,b]);test.push([]);}
  const pc=new Uint8Array(1<<n);for(let s=1;s<pc.length;s++)pc[s]=pc[s>>1]+(s&1);
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++)test[indices[c][d]].push((1<<a)|(1<<b)|(1<<c)|(1<<d));
  const realized=new Uint8Array(1<<pairs.length),arcs=Array(n).fill(0);let admissible=0;
  function visit(i,bits){if(i)for(const s of test[i-1]){if(!arcs.some((r,j)=>(s>>j&1)&&pc[s&r]>=2))return;}
    if(i===pairs.length){realized[bits]=1;admissible++;return;}
    const [a,b]=pairs[i];visit(i+1,bits|1<<i);arcs[a]|=1<<b;visit(i+1,bits);arcs[a]^=1<<b;arcs[b]|=1<<a;visit(i+1,bits);arcs[b]^=1<<a;
  }visit(0,0);
  let graphs=0;for(let mask=0;mask<realized.length;mask++){
    const g=Array(n).fill(0);for(let i=0;i<pairs.length;i++)if(mask>>i&1){const [a,b]=pairs[i];g[a]|=1<<b;g[b]|=1<<a;}
    let remaining=(1<<n)-1;for(;;){let v=-1;for(let i=0;i<n;i++)if((remaining>>i&1)&&pc[g[i]&remaining]<=1){v=i;break;}if(v<0)break;remaining^=1<<v;}
    const criterion=!remaining||(pc[remaining]===3&&g.every((r,i)=>!(remaining>>i&1)||pc[remaining&r]===2));
    if(+criterion!==realized[mask])throw Error("disagreement on "+n+" "+mask);graphs+=+criterion;
  }
  return {n,undirectedGraphs:realized.length,admissibleOrientations:admissible,realizableBlankGraphs:graphs};
}
console.log(JSON.stringify([1,2,3,4,5,6].map(auditCharacterization)));
