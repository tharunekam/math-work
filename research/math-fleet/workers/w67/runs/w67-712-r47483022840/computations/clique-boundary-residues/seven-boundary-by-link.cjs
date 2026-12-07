function reverseProfile() {
  const pop = new Uint8Array(1<<20)
  for(let x=1;x<pop.length;x++) pop[x]=pop[x>>1]+(x&1)
  const words=Array.from({length:64},(_,x)=>x), pairs=words.filter(x=>pop[x]===2), triples=words.filter(x=>pop[x]===3)
  const index=(list,Q)=>list.reduce((acc,x,i)=>(x&Q)===x?acc+2**i:acc,0)
  const four=words.filter(x=>pop[x]===4).map(x=>index(triples,x))
  const score=new Int16Array(1<<20)
  for(let f=0;f<score.length;f++) {
    let s=0
    for(const q of four){const b=pop[q&f];if(b===4){s=-1;break} s+=b*(3-b)}
    score[f]=s
  }
  function permute(order) {
    if(order.length===6)return [pairs.map(P=>{
      let Q=0;for(let i=0;i<6;i++)if((P>>i)&1)Q|=1<<order[i]
      return pairs.indexOf(Q)
    })]
    return Array.from({length:6},(_,i)=>i).filter(i=>!order.includes(i)).flatMap(i=>permute([...order,i]))
  }
  const perm=permute([]),seen=new Uint8Array(1<<15),inside=triples.map(T=>index(pairs,T))
  const rows=Array.from({length:36},(_,edges)=>({edges,count:0,min:null}));let graphs=0,visits=0,weighted=0
  for(let link=0;link<seen.length;link++){
    if(seen[link])continue
    graphs++
    const orbit=new Set(perm.map(p=>p.reduce((v,j,i)=>v+(((link>>i)&1)<<j),0)))
    for(const x of orbit)seen[x]=1
    let allow=0,base=0;const delta=[]
    for(let i=0;i<20;i++){
      const k=pop[inside[i]&link]
      if(k<3)allow|=1<<i
      base+=k*(3-k)
      delta.push((k+1)*(2-k)-k*(3-k))
    }
    const lower=new Int16Array(1024),upper=new Int16Array(1024)
    for(let x=1;x<1024;x++){const bit=x&-x,i=31-Math.clz32(bit);lower[x]=lower[x-bit]+delta[i];upper[x]=upper[x-bit]+delta[i+10]}
    for(let f=allow;;f=(f-1)&allow){
      visits++
      if(score[f]>=0){const row=rows[pop[link]+pop[f]],s=score[f]+base+lower[f&1023]+upper[f>>>10]
        row.count+=orbit.size;weighted+=orbit.size;if(row.min===null||s<row.min)row.min=s
      }
      if(f===0)break
    }
  }
  return {link_graph_classes:graphs,examined_old_family_subsets:visits,labelled:weighted,rows:rows.filter(x=>x.count)}
}

console.log(JSON.stringify(reverseProfile(),null,2));
