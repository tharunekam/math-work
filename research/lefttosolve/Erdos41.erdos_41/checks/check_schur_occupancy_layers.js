function run() {
  function scores(counts,radii) {
    const n=i=>counts[i-1]||0;
    let charged=0,ordered=0,positiveLevels=0,rankCharge=0,lowerMassCost=0;
    const maxLevel=Math.max(0,...counts);
    for(const r of radii){
      for(let k=1;k<=maxLevel;++k){
        let sites=0;
        for(let i=1;i<=2*r;++i) if(n(i)>=k)++sites;
        const e=Math.max(0,sites-r);
        charged+=(k**3-(k-1)**3)*(3*e*e-e);
        if(e)++positiveLevels;
      }
      const sorted=Array.from({length:2*r},(_,i)=>n(i+1)).sort((a,b)=>b-a);
      let lower=0,weighted=0;
      for(let j=1;j<=r;++j){const value=sorted[r+j-1];lower+=value;weighted+=(3*j-2)*value**3;}
      if(3*lower**3>4*r*weighted)throw Error("lower-half mass");
      rankCharge+=2*weighted;lowerMassCost+=lower**3/r;
      for(let z=r+1;z<=2*r;++z)
        for(let i=1;i<z;++i)ordered+=n(i)*n(z-i)*n(z);
    }
    if(charged!==rankCharge||3*lowerMassCost>4*ordered)throw Error("sorted-layer identity or joint lower mass");
    if(charged>2*ordered)throw Error("layered Schur deficit exceeds pair triples");
    return {charged,ordered,positiveLevels};
  }
  let arrays=0,nonzero=0,positiveLevels=0,exactNonzero=0;
  for(let code=0;code<4**8;++code){
    const counts=Array.from({length:8},(_,i)=>Math.floor(code/4**i)%4);
    const stat=scores(counts,[1,2,4]);
    ++arrays;
    if(stat.charged)++nonzero;
    if(stat.charged>0&&stat.charged===2*stat.ordered)++exactNonzero;
    positiveLevels+=stat.positiveLevels;
  }
  const rows=[
    [0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566,3313,3722,5090,5665,7016],
    [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],
    [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]
  ];
  let trueWidths=0,activeWidths=0,maxCharge=0,positiveTrueLevels=0,zeroCellRecords=0,anchoredHighPairs=0,paletteHoles=0;
  for(const row of rows)for(let T=1;T<=512;++T){
    const cells=new Map();
    for(const a of row){const cell=Math.floor(a/T);cells.set(cell,1+(cells.get(cell)||0));}
    const n0=cells.get(0)||0;
    const zero=n0*n0*(n0-1)/2;
    let anchored=0,positive=0;
    for(const [i,x] of cells)if(i>0){
      anchored+=n0*x*(x-1);positive+=x*(x+1)/2*(cells.get(2*i)||0);
      for(const [j,y] of cells)if(j>i)positive+=x*y*(cells.get(i+j)||0);
    }
    const holes=row.filter(a=>a<=2*T-2).length, labels=new Set();
    for(let i=0;i<row.length;++i)for(let j=i;j<row.length;++j)for(const z of row){
      const x=row[i],y=row[j];
      if(z===x||z===y||Math.floor(z/T)!==Math.floor(x/T)+Math.floor(y/T))continue;
      const label=x+y-z;
      if(row.includes(label)||labels.has(label)||label<1-T||label>2*T-2)throw Error("absolute proper palette");
      labels.add(label);
    }
    if(labels.size!==zero+anchored+positive||labels.size+holes>3*T-2)throw Error("joint full-cell cap");
    zeroCellRecords+=zero;anchoredHighPairs+=anchored;paletteHoles+=holes;
    const n=Array(32).fill(0);
    for(const a of row){const i=Math.floor(a/T);if(i>=1&&i<=32)++n[i-1];}
    const stats=scores(n,[1,2,4,8,16]);
    if(stats.charged>4*(3*T-2)||stats.ordered>2*(3*T-2))throw Error("true B3 palette overflow");
    ++trueWidths;if(stats.charged)++activeWidths;
    positiveTrueLevels+=stats.positiveLevels;
    maxCharge=Math.max(maxCharge,stats.charged);
  }
  return {arrays,nonzero,positiveLevels,exactNonzero,trueWidths,activeWidths,maxCharge,positiveTrueLevels,zeroCellRecords,anchoredHighPairs,paletteHoles};
}

console.log(JSON.stringify(run(),null,2));
