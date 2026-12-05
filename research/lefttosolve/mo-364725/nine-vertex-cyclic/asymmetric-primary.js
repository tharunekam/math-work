function asymmetric() {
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
  const apices=[8,7,6,5,4,3,2,1,0];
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

  function seed(p,m) {
    let seen=new Set(), all=[];
    for(let i=0;i<tetrahedra.length;i++) if(!seen.has(i)) {
      let orb=[];
      for(let b=0;b<p;b++) {
        let f=tetrahedra[i].map(q=>q<p?(q+b)%p:q).sort((a,b)=>a-b);
        let j=tetId.get(key(f));
        if(!seen.has(j)) { seen.add(j); orb.push(j); }
      }
      all.push(orb);
    }
    return all.flatMap((o,j)=>m&(1<<j)?o:[]);
  }
  function fullResidue(pair,piv) {
    let [x,y]=pair;
    for(let j=55;j>=0;j--) {
      const set=j<32?(x & (1<<j)):(y & (1<<(j-32)));
      if(set && piv[j]) { x^=piv[j][0]; y^=piv[j][1]; }
    }
    return [x,y];
  }
  function allResidues(ids,cols) {
    const piv=Array(56).fill(null);
    let size=0;
    for(const i of ids) {
      let [x,y]=fullResidue(cols[i],piv);
      if(x||y) {
        const j=y?63-Math.clz32(y):31-Math.clz32(x);
        piv[j]=[x,y];size++;
      }
    }
    return {size, residues:cols.map(pair=>fullResidue(pair,piv))};
  }
  const output=[];
  for(const [p,mask] of [[7,57728],[5,38196]]) {
    const pool=seed(p,mask), inPool=new Set(pool);
    if(pool.length!==35)throw Error("wrong seed");
    const outside=tetrahedra.map((_,i)=>i).filter(i=>!inPool.has(i));
    const totals={}, residual=[];
    const choices=[[]];
    for(let i=0;i<outside.length;i++) {
      choices.push([outside[i]]);
      for(let j=i+1;j<outside.length;j++) choices.push([outside[i],outside[j]]);
    }
    const allDeletes=[];
    for(let i=0;i<pool.length;i++) {
      allDeletes.push([pool[i]]);
      for(let j=i+1;j<pool.length;j++) allDeletes.push([pool[i],pool[j]]);
    }
    for(const del of allDeletes) {
      const base=pool.filter(t=>!del.includes(t));
      const support=new Set(base.flatMap(t=>boundary[t]));
      const top=allResidues(base,topColumns), lower=allResidues([...support],midColumns);
      if(top.size!==base.length) throw Error("seed not binary independent");
      const extras=boundary.map(bs=>bs.filter(t=>!support.has(t)));
      for(const add of choices) {
        const k=base.length+add.length;
        const delta=add.length===0?[]:add.length===1?extras[add[0]]:
          extras[add[0]].concat(extras[add[1]].filter(t=>!extras[add[0]].includes(t)));
        let outcome;
        if(support.size+delta.length>28+k) outcome="triangle_count";
        else {
          const a=add.length?top.residues[add[0]]:[-1,-1];
          const b=add.length>1?top.residues[add[1]]:[-2,-2];
          const dep=(!(a[0]||a[1]) || !(b[0]||b[1]) ||
                     (add.length===2 && a[0]===b[0] && a[1]===b[1]));
          if(dep) outcome="top_kernel_mod2";
          else if(support.size+delta.length-lower.size-rank(delta,lower.residues)>k)
            outcome="middle_homology_mod2";
          else {
            const forced=base.concat(add);
            outcome="residual";
            for(let a=0;a<apices.length;a++) if(peels(forced,charts[a])) {outcome="unit";break;}
            if(outcome==="residual") {residual.push([del,add]);}
          }
        }
        totals[outcome]=(totals[outcome]||0)+1;
      }
    }
    if(Object.values(totals).reduce((a,b)=>a+b,0)!==2637810) throw Error("incomplete exchange search");
    output.push({p,mask,seed:pool,totals,residual});
  }
  return output;
}

if (typeof module !== "undefined") module.exports = asymmetric;
if (typeof require !== "undefined" && require.main === module) console.log(JSON.stringify(asymmetric()));
