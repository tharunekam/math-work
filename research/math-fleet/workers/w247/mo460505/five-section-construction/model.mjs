export function markedChoices(blocks, perm, visit) {
  const points=Array.from({length:13},(_,i)=>i)
  const mask=r=>r.reduce((a,x)=>a|(1<<x),0)
  const pts=u=>points.filter(x=>u>>x&1)
  const image=u=>points.reduce((a,x)=>a|(((u>>x)&1)<<perm[x]),0)
  function orbit(u) {
    const r=[u]
    for(let v=image(u);v!==u;v=image(v))r.push(v)
    return r
  }
  const pairId=new Map, capacity=[],owner=new Map, counts=new Map
  let pairCount=0
  for(let i=0;i<13;i++)for(let j=0;j<i;j++){
    const u=1<<i|1<<j
    if(!pairId.has(u)){
      for(const v of orbit(u))pairId.set(v,pairCount)
      pairCount++
    }
  }
  for(const b of blocks){const u=mask(b);counts.set(u,1+(counts.get(u)||0))}
  for(const [u,count] of counts){
    if(counts.get(image(u))!==count)throw Error('not a support automorphism')
    if(owner.has(u))continue
    for(const v of orbit(u))owner.set(v,capacity.length)
    capacity.push(count)
  }
  const inc=Array.from({length:pairCount},()=>[])
  for(let i=0;i<13;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
    const first=1<<i|1<<j|1<<k, triples=orbit(first)
    if(Math.min(...triples)!==first)continue
    const pairs=new Set, columns=new Set
    for(const h of triples){
      const v=pts(h)
      for(let a=0;a<3;a++)for(let b=0;b<a;b++){
        const q=1<<v[a]|1<<v[b]
        pairs.add(q);columns.add(pairId.get(q))
      }
    }
    if(pairs.size!==3*triples.length)continue
    for(const u of counts.keys()){
      if((u&first)!==first)continue
      const supports=orbit(u), cost=triples.length/supports.length, id=owner.get(u)
      if(!Number.isInteger(cost)||cost>capacity[id])continue
      const rows=triples.map((h,a)=>({H:pts(h),T:pts(supports[a%supports.length]^h)}))
      const option={columns:[...columns],rows,cost,id}
      for(const c of columns)inc[c].push(option)
    }
  }
  const open=Array(pairCount).fill(true), selected=[]
  let markings=0
  function search(left){
    if(!left){
      if(capacity.some(v=>v))throw Error('unfinished six-set')
      markings++;visit(selected.flatMap(o=>o.rows));return
    }
    let fewest=null
    for(let i=0;i<pairCount;i++)if(open[i]){
      const allowed=inc[i].filter(o=>capacity[o.id]>=o.cost&&o.columns.every(c=>open[c]))
      if(!allowed.length)return
      if(!fewest||allowed.length<fewest.length)fewest=allowed
    }
    for(const o of fewest){
      selected.push(o);capacity[o.id]-=o.cost
      for(const c of o.columns)open[c]=false
      search(left-o.columns.length)
      for(const c of o.columns)open[c]=true
      capacity[o.id]+=o.cost;selected.pop()
    }
  }
  search(pairCount)
  return markings
}

export function lift(rows) {
  const field=[0,1,2,3,4], inverse=[0,1,3,2,4], n=78
  const entries=rows.map(({H,T},h)=>{
    const row=new Map(H.map(i=>[i,-1]))
    T.forEach((i,a)=>row.set(i,3*h+a))
    return row
  })
  const equations=[],inequalities=[], zero=()=>new Uint8Array(n)
  function add(a,i,c){if(i>=0)a[i]=(a[i]+c+5)%5}
  function diff(a,[i,j],c){add(a,i,c);add(a,j,-c)}
  for(let x=0;x<13;x++)for(let y=0;y<x;y++){
    const pairs=entries.filter(v=>v.has(x)&&v.has(y)).map(v=>[v.get(x),v.get(y)])
    if(pairs.length!==5)throw Error('unbalanced pair')
    const e=zero()
    for(const pair of pairs)diff(e,pair,1)
    equations.push(e)
    for(let a=0;a<5;a++)for(let b=0;b<a;b++){
      const f=zero();diff(f,pairs[a],1);diff(f,pairs[b],-1);inequalities.push(f)
    }
  }
  for(let h=0;h<26;h++)for(let i=0;i<3;i++){
    const f=zero();add(f,3*h+i,1);inequalities.push(f)
    for(let j=0;j<i;j++){const g=zero();diff(g,[3*h+i,3*h+j],1);inequalities.push(g)}
  }
  const pivots=Array(n).fill(null)
  function reduce(f){
    for(let i=n-1;i>=0;i--)if(f[i]&&pivots[i]){
      const a=5-f[i]
      for(let j=0;j<=i;j++)f[j]=(f[j]+a*pivots[i][j])%5
    }
  }
  for(const e of equations){
    reduce(e)
    const i=e.findLastIndex(x=>x!==0)
    if(i<0)continue
    const a=inverse[e[i]]
    for(let j=0;j<=i;j++)e[j]=e[j]*a%5
    pivots[i]=e
  }
  const free=pivots.flatMap((r,i)=>r?[]:[i]), d=free.length
  if(!d)return{d,table:null}
  const last=free.map(()=>[]),seen=new Set
  for(const f of inequalities){
    reduce(f)
    const v=free.map(i=>f[i]),lead=v.find(x=>x!==0)
    if(!lead)return{d,table:null}
    const u=v.map(x=>x*inverse[lead]%5),key=u.join(',')
    if(!seen.has(key)){seen.add(key);last[u.findLastIndex(x=>x!==0)].push(u)}
  }
  function search(x){
    const i=x.length
    if(i===d)return x
    for(const a of field){
      if(!i&&a>1)break
      const y=[...x,a]
      if(last[i].every(v=>y.reduce((s,t,j)=>s+t*v[j],0)%5!==0)){
        const r=search(y);if(r)return r
      }
    }
    return null
  }
  const answer=search([])
  if(!answer)return{d,table:null}
  const val=Array(n).fill(0)
  free.forEach((i,a)=>val[i]=answer[a])
  for(let i=0;i<n;i++)if(pivots[i]){
    const s=pivots[i].slice(0,i).reduce((t,z,j)=>t+z*val[j],0)
    val[i]=(5-s%5)%5
  }
  const table=Array.from({length:13},(_,i)=>[65,...field.map(t=>5*i+t)])
  for(const [h,{H,T}]of rows.entries())for(const t of field)
    table.push([...H.map(i=>5*i+t),...T.map((i,j)=>5*i+(t+val[3*h+j])%5)])
  const occ=new Uint8Array(66*66)
  for(const b of table)for(const x of b)for(const y of b)occ[66*x+y]++
  for(let i=0;i<66;i++)for(let j=0;j<=i;j++)
    if(occ[66*i+j] !== (i===j?13:1))throw Error('invalid lifted block intersection')
  if(table.length!==143||field.some(t=>table.some(b=>![0,1,3].includes(
    b.filter(i=>i<65&&i%5===t).length))))throw Error('invalid lifted section')
  return {d,table}
}

export function cyclicCases(){
  const H=[[0,1,4],[0,2,7]], points=Array.from({length:13},(_,i)=>i)
  const pool=H.map(h=>{
    const choices=[],other=points.filter(i=>!h.includes(i))
    for(let i=0;i<10;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
      const T=[other[k],other[j],other[i]],s=[...h,...T],d=Array(6).fill(0)
      for(let a=0;a<6;a++)for(let b=0;b<a;b++){
        const v=Math.abs(s[a]-s[b]);d[Math.min(v,13-v)-1]++
      }
      choices.push({T,d})
    }
    return choices
  })
  const cases=[]
  for(const a of pool[0])for(const b of pool[1]){
    if(!a.d.every((x,i)=>x+b.d[i]===5))continue
    const rows=[a,b].flatMap((v,i)=>points.map(t=>({
      H:H[i].map(x=>(x+t)%13),T:v.T.map(x=>(x+t)%13)
    })))
    const {d,table}=lift(rows)
    cases.push({lightTriples:[a.T,b.T],dimension:d,lifts:Number(table!==null)})
  }
  return cases
}
