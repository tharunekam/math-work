// Verify a primitive physical three-roof-star family with no intrinsic column basis.
// The two full signed minors in the certificate use literal canonical simplex incidence.
function replay() {
  const sorted = v => v.slice().sort((a,b) => a-b)
  const key = v => sorted(v).join(",")
  const strip = (v,i) => v.filter(x => x !== i)
  const subsets = v => v.map(i => strip(v,i))
  function incidence(r,t) {
    const i = t.findIndex(x => !r.includes(x))
    return i >= 0 && r.length === t.length-1 && r.every(x=>t.includes(x)) ? (i%2 ? -1 : 1) : 0
  }
  const parents=new Map()
  function root(x) {
    if (!parents.has(x)) parents.set(x,x)
    while (parents.get(x)!==x) x=parents.get(x)
    return x
  }
  function det(matrix) {
    const a=matrix.map(row=>row.map(BigInt))
    let prev=1n, sign=1n
    for (let i=0;i<a.length-1;i++) {
      let p=i
      while (p<a.length && a[p][i]===0n) p++
      if (p===a.length) return 0n
      if (p!==i) { [a[i],a[p]]=[a[p],a[i]]; sign = -sign }
      const v=a[i][i]
      for (let j=i+1;j<a.length;j++) for (let k=i+1;k<a.length;k++) {
        const n=v*a[j][k]-a[j][i]*a[i][k]
        if (n%prev) throw Error("Bareiss division")
        a[j][k]=n/prev
      }
      prev=v
    }
    return sign*a.at(-1).at(-1)
  }
  const colors=[0,1,2], triangles=[], ring=[]
  function add(v,d) {
    if (new Set(v.map(a=>colors[a])).size!==3) throw Error("color collision")
    triangles.push(sorted(v));ring.push(d)
  }
  for (const [d,start] of [[2,3],[3,9]]) {
    const length=3*d, polygon=[]
    for (let j=0;j<length;j++) { colors[start+j]=(j+2)%3; polygon.push(start+j) }
    for (let j=0;j<length;j++) {
      const a=j%3,b=(j+1)%3,x=start+j,y=start+(j+1)%length
      add([a,b,x],d); add([b,x,y],d)
    }
    while (polygon.length>3) {
      const n=polygon.length
      const i=polygon.findIndex((x,j)=>colors[polygon[(j+n-1)%n]]!==colors[polygon[(j+1)%n]])
      if (i<0) {
        const used=new Set(polygon.map(x=>colors[x]))
        const center=colors.length
        colors.push([0,1,2].find(c=>!used.has(c)))
        for(let j=0;j<n;j++) add([center,polygon[j],polygon[(j+1)%n]],d)
        polygon.length=0
        break
      }
      add([polygon[(i+n-1)%n],polygon[i],polygon[(i+1)%n]],d)
      polygon.splice(i,1)
    }
    if(polygon.length===3) add(polygon,d)
  }
  if(new Set(triangles.map(key)).size!==triangles.length)throw Error("collapsed facet")
  const edges=new Map()
  triangles.forEach((f,j)=>subsets(f).forEach(e=>{
    const k=key(e)
    if(!edges.has(k))edges.set(k,{edge:e,labels:[],part:3-colors[e[0]]-colors[e[1]]})
    edges.get(k).labels.push(j)
  }))
  const signs=Array(triangles.length).fill(0)
  for(const d of [2,3]) {
    const seed=ring.indexOf(d)
    signs[seed]=1
    const stack=[seed]
    while(stack.length) {
      const j=stack.pop()
      for(const e of subsets(triangles[j])) {
        const indices=edges.get(key(e)).labels
        if(indices.length!==2)continue
        const k=indices[0]===j?indices[1]:indices[0], value=-signs[j]
        if(signs[k]&&signs[k]!==value)throw Error("nonorientable colored disk")
        if(!signs[k]){signs[k]=value;stack.push(k)}
      }
    }
  }
  if(signs.includes(0))throw Error("disconnected disk interior")
  const checkB=z=>[...edges.values()].every(e=>e.labels.reduce((s,j)=>s+z[j],0)===0)
  let coef
  for(const flip of [1,-1]) {
    const z=signs.map((v,j)=>v*(ring[j]===2?3:2*flip))
    if(checkB(z))coef=z
  }
  if(!coef)throw Error("no primitive seam relation")
  const Y=[0,1,2,3], exterior=j=>4+j, ridges=[0,1,2].map(i=>strip(Y,i+1))
  const ray=(i,j)=>sorted([...ridges[i],exterior(j)])
  const tops=triangles.map((_,j)=>[...Y,exterior(j)]), rel=coef.slice(), window=[]
  for(const {edge,labels,part} of edges.values()) {
    const center=labels[0], centerRay=ray(part,center)
    const a=root(edge[0]),b=root(edge[1])
    if(a===b) window.push(centerRay)
    else parents.set(a,b)
    for(const j of labels.slice(1)) {
      const leaf=ray(part,j),local=sorted([...ridges[part],exterior(j),exterior(center)])
      const unit=incidence(leaf,local)
      if(Math.abs(unit)!==1)throw Error("nonunit branch edge")
      tops.push(local);window.push(leaf)
      rel.push(-coef[j]*incidence(leaf,tops[j])/unit)
    }
  }
  const fullMiddle=[...new Map(tops.flatMap(subsets).map(f=>[key(f),f])).values()]
  const H=fullMiddle.filter(f=>ridges.some(r=>incidence(r,f)))
  if(new Set(tops.map(key)).size!==tops.length || new Set(window.map(key)).size!==window.length ||
     !tops.every(f=>f.includes(0)) || H.length!==3*triangles.length+1)throw Error("roof realization")
  if(H.some(r=>tops.reduce((v,t,j)=>v+incidence(r,t)*rel[j],0)))throw Error("physical coefficient mismatch")
  if(window.length!==tops.length-1 || rel.some(c=>![2,3].includes(Math.abs(c))))throw Error("bad corank")
  const determinants=[2,3].map(d=>{
    const j=ring.indexOf(d), kept=tops.filter((_,i)=>i!==j)
    const n=Number(det(window.map(r=>kept.map(t=>incidence(r,t)))))
    if(Math.abs(n)!==Math.abs(rel[j]))throw Error("incorrect genuine rank-sized minor")
    return n
  })
  return {colored_vertices:colors.length,colored_edges:edges.size,colored_triangles:triangles.length,
    physical_vertices:triangles.length+4,physical_rows:H.length,physical_columns:tops.length,
    physical_rank:window.length,two_physical_determinants:determinants,
    bases_of_index_two:rel.filter(v=>Math.abs(v)===2).length,
    bases_of_index_three:rel.filter(v=>Math.abs(v)===3).length}
}
if (typeof module !== "undefined" && require.main === module) console.log(JSON.stringify(replay()))
