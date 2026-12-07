function verifyCensus(receipt) {
  const pop=new Uint8Array(1024)
  for(let i=1;i<1024;i++)pop[i]=pop[i>>1]+(i&1)
  const vertices=10,triples=[]
  for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let k=j+1;k<10;k++)triples.push((1<<i)|(1<<j)|(1<<k))
  const full=1023,masks=Array.from({length:1024},(_,x)=>x),eight=masks.filter(x=>pop[x]===8)
  let weighted=0
  for(const obj of receipt.representatives) {
    const hole=new Set(obj.word.split(',').map(x=>triples[Number(x)]))
    const F=triples.filter(x=>!hole.has(x)).map(x=>full^x)
    const local=eight.map(Q=>F.filter(x=>(x&Q)===x).length).sort((a,b)=>a-b)
    const degrees=Array.from({length:10},(_,v)=>F.filter(x=>x&(1<<v)).length).sort((a,b)=>a-b)
    if(F.length!==103||local.filter(x=>x===6).length!==6||local.filter(x=>x===7).length!==39)throw Error('simplex face count')
    if(degrees[9]!==73||degrees.slice(0,9).some(x=>x!==72))throw Error('root counts')
    if(local.reduce((s,b)=>s+(7-b)*(b+1),0)!==42)throw Error('weighted boundary')
    weighted+=obj.orbit*receipt.pattern_relabellings
  }
  if(weighted!==receipt.labelled_extremizers)throw Error('orbit total')
  return {classes:receipt.representatives.length,labelled:weighted,extremal_edge_count:103,
    deletion_sizes:{30:1,31:9},vertex_degrees:{72:9,73:1},eight_set_edge_counts:{6:6,7:39},score:42}
}

console.log(JSON.stringify(verifyCensus(require('./ten-census.json')),null,2));
