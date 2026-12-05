// Enumerate all nine-vertex tetrahedron families invariant under (0 1 2 3 4).
function cyclicFive() {
  const choose = (n, k, start=0, prefix=[], result=[]) => {
    if (!k) { result.push(prefix); return result; }
    for (let i=start;i<=n-k;i++) choose(n,k-1,i+1,prefix.concat(i),result);
    return result;
  };
  const edges=choose(9,2), triangles=choose(9,3), tetrahedra=choose(9,4);
  const facets = f => f.map((_,i)=>f.slice(0,i).concat(f.slice(i+1)));
  const key = f => f.join(",");
  const indexOf = faces => new Map(faces.map((f,i)=>[key(f),i]));
  const triId=indexOf(triangles), tetId=indexOf(tetrahedra);
  const boundary=tetrahedra.map(f=>facets(f).map(t=>triId.get(key(t))));
  function perms(xs) {
    if (!xs.length) return [[]];
    return xs.flatMap((a,i)=>perms(xs.filter((_,j)=>j!==i)).map(t=>[a,...t]));
  }
  const fixed=[5,6,7,8];
  const transform = (f,a,b,p) => f.map(x=>x<5?(a*x+b)%5:p[x-5]).sort((x,y)=>x-y);
  const ungrouped = new Set(tetrahedra.map((_,i)=>i)), groups=[];
  const labels = new Uint8Array(tetrahedra.length);
  while (ungrouped.size) {
    const id=ungrouped.values().next().value, orbit=[];
    for(let b=0;b<5;b++) {
      const j=tetId.get(key(transform(tetrahedra[id],1,b,fixed)));
      if(ungrouped.delete(j)) {labels[j]=groups.length;orbit.push(j);}
    }
    groups.push(orbit);
  }
  if(groups.length!==26) throw Error("Expected 26 orbits");
  const symmetries=[];
  for(let a=1;a<5;a++) for(const p of perms(fixed))
    symmetries.push(groups.map(g=>labels[tetId.get(key(transform(tetrahedra[g[0]],a,0,p)))]));
  const tables = symmetries.map(g => {
    const lo=new Uint32Array(8192), hi=new Uint32Array(8192);
    for(let n=1;n<8192;n++) {
      const m=n&(n-1), bit=31-Math.clz32(n^m);
      lo[n]=lo[m]|(1<<g[bit]); hi[n]=hi[m]|(1<<g[bit+13]);
    }
    return [lo,hi];
  });
  function project(faces,lower) {
    const positions=indexOf(lower.filter(s=>!s.includes(8)));
    return faces.map(f=>{
      let low=0, high=0;
      for(const g of facets(f)) {
        const i=positions.get(key(g));
        if(i===undefined) continue;
        if(i<32) low|=1<<i; else high|=1<<(i-32);
      }
      return [low,high];
    });
  }
  const topColumns=project(tetrahedra,triangles), midColumns=project(triangles,edges);
  function rank(indices,columns,requireIndependence=false) {
    const low = new Int32Array(56), high = new Int32Array(56);
    let r=0;
    for(const i of indices) {
      let [x,y]=columns[i];
      let inserted=false;
      while(x||y) {
        const j = y ? 63-Math.clz32(y) : 31-Math.clz32(x);
        if(!low[j]&&!high[j]) { low[j]=x;high[j]=y;r++;inserted=true;break; }
        x ^= low[j]; y ^= high[j];
      }
      if(requireIndependence&&!inserted) return -1;
    }
    return r;
  }
  const apices=[8,7,6,5,0];
  const charts=apices.map(a=>boundary.map(t=>t.filter(i=>!triangles[i].includes(a))));
  function peels(ids,chart) {
    const degree=new Uint8Array(84), sole=new Uint8Array(84), queue=[];
    for(const t of ids) for(const i of chart[t]) {degree[i]++;sole[i]^=t;}
    for(let i=0;i<84;i++) if(degree[i]===1) queue.push(i);
    let left=ids.length;
    while(queue.length) {
      const i=queue.pop();
      if(degree[i]!==1) continue;
      const t=sole[i];left--;
      for(const s of chart[t]) {
        degree[s]--;sole[s]^=t;
        if(degree[s]===1) queue.push(s);
      }
    }
    return !left;
  }
  const seen=new Uint8Array(1<<23), marked=(n)=>seen[n>>3]&(1<<(n&7));
  const residual=[], totals={}, representativeTotals={};
  const triangleOrbits=groups.map(g=>[...new Set(g.flatMap(t=>boundary[t]))]);
  const stamp=new Int32Array(84);
  let reps=0, orbitSum=0;
  for(let mask=0;mask<(1<<26);mask++) {
    if(marked(mask)) continue;
    let copies=0;
    for(const [lo,hi] of tables) {
      const orbit=lo[mask&8191]|hi[mask>>13];
      if(!marked(orbit)) { seen[orbit>>3]|=1<<(orbit&7);copies++; }
    }
    if(!copies) throw Error("empty relabeling class");
    orbitSum+=copies;reps++;
    let parts=[],n=0;
    for(let m=mask;m;m&=m-1) {
      const i=31-Math.clz32(m&-m);parts.push(i);n+=groups[i].length;
    }
    let outcome="top_dimension";
    if(n<=56) {
      const ids=parts.flatMap(i=>groups[i]);
      outcome="top_kernel_mod2";
      if(rank(ids,topColumns,true)!==-1) {
        const support=[];
        for(const j of parts) for(const i of triangleOrbits[j]) {
          if(stamp[i]!==mask+1) {stamp[i]=mask+1;support.push(i);}
        }
        outcome="triangle_count";
        if(support.length<=28+n) {
          outcome="middle_homology_mod2";
          if(support.length-rank(support,midColumns)<=n) {
            outcome="residual";
            for(let j=0;j<apices.length;j++) if(peels(ids,charts[j])) {outcome="cone_"+apices[j];break;}
            if(outcome==="residual") residual.push([mask,copies]);
          }
        }
      }
    }
    totals[outcome]=(totals[outcome]||0)+copies;
    representativeTotals[outcome]=(representativeTotals[outcome]||0)+1;
  }
  if(orbitSum!==(1<<26)) throw Error("incomplete partition");
  return {total:orbitSum,representatives:reps,totals,representativeTotals,residual};
}

console.log(JSON.stringify(cyclicFive()));
