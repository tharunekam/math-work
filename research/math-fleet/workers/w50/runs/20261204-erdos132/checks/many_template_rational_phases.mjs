function replayFamilies() {
  const templates=[
    [[1,0]], [[0,1]], [[1,0],[0,1]], [[2,0],[-2,0]],
    [[1,1],[-1,1],[2,0]], [[2,1],[0,2],[1,-1]],
    [[1,0],[0,1],[-1,0],[0,-1]], [[1,2],[2,-1],[3,0]]
  ];
  const norm=([x,y])=>x*x+y*y;
  const sig=(a,b)=>[norm(a)+norm(b),b[0]*a[0]+b[1]*a[1],b[1]*a[0]-b[0]*a[1]].join(',');
  const mul=([x,y],[z,w])=>[x*z-y*w,x*w+y*z];
  const dist=(a,b)=>{const x=a[0]-b[0],y=a[1]-b[1];return x*x+y*y;};
  const coords=templates.map(A=>A.map(([x,y])=>[BigInt(x),BigInt(y)]));
  const pairCounts=templates.map(A=>templates.map(B=>new Set(A.flatMap(a=>B.map(b=>sig(a,b)))).size));
  const zero=BigInt(0);
  const result={templates_per_body:templates.length,bodies:4,parameters:[0,1,2,3,4,5],
    configurations:0,parameters_checked:0,ordinary_cross_edges:0,
    checks_with_generic_cardinality:0,checks_with_only_rare_cross_lengths:0,
    every_configuration_has_verified_rational_witness:0,maximum_least_witness:0};
  const phases=result.parameters.map(k=>{
    const K=BigInt(k),Q=1n+K*K;
    let v=[1n-K*K,2n*K];
    const rows=[];
    for(const h of [1,2,4,8]){
      const scale=Q**BigInt(8-h);
      rows.push(coords.map(A=>A.map(a=>mul(a,v).map(x=>x*scale))));
      v=mul(v,v);
    }
    return rows;
  });
  const N=templates.length;
  for(let code=0;code<N**4;++code){
    let c=code; const ids=[];
    for(let i=0;i<4;++i){ids.push(c%N);c=Math.floor(c/N);}
    let upper=0;
    for(let i=0;i<4;++i) for(let j=i+1;j<4;++j) upper+=pairCounts[ids[i]][ids[j]];
    let witness=null;
    for(let k=0;k<phases.length;++k){
      const parts=ids.map((id,i)=>phases[k][i][id]);
      const staticD=new Set([zero]),cross=new Map(),seen=new Set();
      for(let i=0;i<4;++i)for(let a=0;a<parts[i].length;++a){
        const x=parts[i][a];seen.add(x.join(','));
        staticD.add(dist(x,[zero,zero]));
        for(let b=a+1;b<parts[i].length;++b)staticD.add(dist(x,parts[i][b]));
        for(let j=i+1;j<4;++j)for(const y of parts[j]){
          const d=dist(x,y);cross.set(d,(cross.get(d)||0)+1);++result.ordinary_cross_edges;
        }
      }
      if(cross.size>upper)throw Error('exceeded Fourier row count');
      if(cross.size===upper)++result.checks_with_generic_cardinality;
      if(cross.size===upper && [...cross.keys()].every(d=>!staticD.has(d))){
        for(const value of cross.values())if(value>seen.size)throw Error('non-rare generic cross edge');
        if(seen.size!==parts.reduce((s,a)=>s+a.length,0))throw Error('overlapping sites');
        ++result.checks_with_only_rare_cross_lengths;
        if(witness===null)witness=k;
      }
      ++result.parameters_checked;
    }
    if(witness===null)throw Error('no rational witness among the sampled parameters');
    ++result.every_configuration_has_verified_rational_witness;
    result.maximum_least_witness=Math.max(result.maximum_least_witness,witness);
    ++result.configurations;
  }
  return result;
}
console.log(JSON.stringify(replayFamilies(),null,2));
