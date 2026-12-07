function sampleMultiplier(){
  let state=98271, r=()=>((state=state*48271%2147483647)%9)-4;
  const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
  const sumsq=m=>[...m.values()].reduce((u,z)=>u+z[0]**2+z[1]**2,0);
  let experiments=0, convolutionTerms=0;
  for(const [s,row] of [[1,[0,3,8,26,43,107,161]],[1,[0,6,14,23,47,68,120,252]],[2,[1,13,169,2197,28561]],[3,[1,17,289,4913]]]){
    const sumRows=[],N=row.length;
    function walk(a,k,lo){if(!k){sumRows.push(a);return}
      for(let i=lo;i<N;i++){const x=a.slice();x[i]++;walk(x,k-1,i)}}
    walk(Array(N).fill(0),s,0);
    const atlas=new Map();
    for(const p of sumRows)for(const n of sumRows){
      const v=p.map((c,j)=>c-n[j]), d=v.reduce((a,x,i)=>a+x*row[i],0);
      if(atlas.has(d)&&atlas.get(d).join(",")!==v.join(","))throw Error("native collision");atlas.set(d,v)
    }
    for(let run=0;run<30;run++){
      const cp=row.map(()=>[r(),r()]), mg=new Map(),mf=new Map();
      for(const [d,v] of atlas){const b=[r(),r()]; for(let j=0;j<N;j++){
        const z=mul(b,cp[j]), a=d+row[j], t=v.slice();t[j]++;
        const k=t.join(",");mg.set(a,plus(mg.get(a)||[0,0],z));mf.set(k,plus(mf.get(k)||[0,0],z));convolutionTerms++;
      }}
      if(sumsq(mg)!==sumsq(mf))throw Error("squared multiplier energy");experiments++;
    }
  }
  return {complex_multiplier_experiments:experiments,degree_shift_terms:convolutionTerms}
}

console.log(JSON.stringify(sampleMultiplier(),null,2));
