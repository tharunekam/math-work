function rowGap(r) {
  let best=[0,Infinity,Infinity,Infinity,Infinity,Infinity]
  const minima=best.slice()
  for(let n=0;n<r+2;n++){
    const next=Array(6).fill(Infinity)
    for(let k=0;k<6;k++)for(let d=1;d<=r;d++){
      const x=(k+d)%6
      next[x]=Math.min(next[x],best[k]+d*(r+1-d))
    }
    for(let k=0;k<6;k++)minima[k]=Math.min(minima[k],next[k])
    best=next
  }
  if(minima[1]!==r||minima[3]!==3*r-6||minima[5]!==3*r-6)throw Error('row residue margin')
  return {rank:r,minimum_by_odd_residue:[minima[1],minima[3],minima[5]]}
}
function physical(r,runs) {
  const m=r+3, pair=[], index=Array.from({length:m},()=>Array(m).fill(-1)), triples=[]
  for(let i=0;i<m;i++)for(let j=0;j<i;j++){index[i][j]=index[j][i]=pair.length;pair.push([j,i])}
  for(let i=0;i<m;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)triples.push({vertices:[k,j,i],pairs:[index[i][j],index[j][k],index[i][k]]})
  let seed=48271*r, rows=0,minExcess=Infinity, baselineTight=0
  const random=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
  const order=triples.map((_,i)=>i)
  for(let iteration=0;iteration<runs;iteration++){
    for(let j=order.length-1;j>0;j--){const k=random()%(j+1);[order[j],order[k]]=[order[k],order[j]]}
    const multiplicity=new Uint16Array(pair.length),deg=new Uint16Array(m)
    let missing=0
    for(const z of order){const T=triples[z];if(!T.pairs.some(x=>!multiplicity[x])&&(random()%1000)>=iteration%211)continue
      missing++;for(const x of T.pairs)multiplicity[x]++;for(const v of T.vertices)deg[v]++}
    const D=new Uint16Array(m),cost=new Uint32Array(m);let unordered=0
    for(let t=0;t<pair.length;t++){const d=multiplicity[t]-1;if(d<0||d>r)throw Error('invalid covering')
      const w=d*(r+1-d);unordered+=w;for(const v of pair[t]){D[v]+=d;cost[v]+=w}}
    let esum=0,bad=0
    for(let i=0;i<m;i++){
      // A present r-edge avoids i iff its complementary triple contains i.
      const e=(m-1)*(m-2)/2-deg[i]
      esum+=e;if(e%3!==1)bad++
      if(2*e+D[i]!==r*(r+2)||!(D[i]%2)||cost[i]<r)throw Error('row moment')
      if(e%3!==1&&cost[i]+6<3*r)throw Error('mod-3 row gap')
      rows++
    }
    if(!bad||esum!==3*(triples.length-missing))throw Error('sampling congruence')
    const extra=unordered-r*m/2;if(extra<r)throw Error('symmetric gap')
    if(extra===r)baselineTight++
    minExcess=Math.min(minExcess,extra)
  }
  return {r,m,runs,rows,minExcess,guaranteedExcess:r,equalityCases:baselineTight}
}
function runChecks(){return {row_minima:Array.from({length:30},(_,i)=>rowGap(7+6*i)),
  physical:[physical(7,10000),physical(13,2500),physical(19,500)]}}

console.log(JSON.stringify(runChecks(),null,2));
