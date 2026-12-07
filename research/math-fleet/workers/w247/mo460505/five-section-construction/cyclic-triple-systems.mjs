function cyclicTripleClassification(){
 const points=Array.from({length:13},(_,i)=>i), mask=r=>r.reduce((a,i)=>a|1<<i,0)
 const orbit=(r,m=1)=>points.map(t=>mask(r.map(i=>(m*i+t)%13)))
 const triples=[]
 for(let i=0;i<13;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
   const r=[k,j,i],a=orbit(r)
   if(mask(r)!==Math.min(...a))continue
   const d=Array(6).fill(0)
   for(let u=0;u<3;u++)for(let v=0;v<u;v++){const x=r[u]-r[v];d[Math.min(x,13-x)-1]++}
   triples.push({r,d})
 }
 const choices=[]
 for(let i=0;i<triples.length;i++)for(let j=0;j<i;j++)
  if(triples[i].d.every((x,h)=>x+triples[j].d[h]===1))choices.push([triples[j].r,triples[i].r])
 const standard=[[0,1,4],[0,2,7]]
 const target=points.slice(1).map(m=>standard.map(r=>Math.min(...orbit(r,m))).sort((a,b)=>a-b).join(','))
 if(choices.some(H=>!target.includes(H.map(mask).sort((a,b)=>a-b).join(','))))throw Error('unclassified cyclic STS')
 return{tripleOrbits:triples.length,presentations:choices.length,pointMultiplierOrbit:new Set(target).size,choices}
}
console.log(JSON.stringify(cyclicTripleClassification(),null,2))
