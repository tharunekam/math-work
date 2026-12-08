export function census(limit) {
  const qs=new Uint32Array(limit+1), masks=new Uint32Array(limit+1),pure=new Uint8Array(limit+1);
  for(let q=2;q<=limit;q++) if(!qs[q]) for(let x=q;x<=limit;x+=q) if(!qs[x]) qs[x]=q;
  const cubes=[1,7,11], rows=[1,2,7,8,10,11,12];
  const byRow=Object.fromEntries(rows.map(r=>[r,{tested:0,pure_cubic:0,other_failures:0}]));
  const pattern = (mask,b) => {
    let t=0;
    while(mask) {const bit=mask & -mask,r=31-Math.clz32(bit);t|=1<<(r*b%19);mask^=bit;}
    return t;
  };
  masks[1]=2;pure[1]=1;
  for(let n=1;n<=limit;n++) {
    if(n>1) {
      const q=qs[n], prev=n/q, d=masks[prev];
      masks[n]=d|pattern(d,q%19);pure[n]=Number(pure[prev]&&cubes.includes(q%19));
    }
    const row=byRow[n%19];if(!row)continue;
    row.tested++;
    const X=masks[n]|pattern(masks[n],2)|pattern(masks[n],4);
    const unweighted=!!(X & pattern(X,18)), weighted=!!(X&pattern(X,(19-n%19)%19));
    if(pure[n]) {
      if(unweighted||weighted)throw Error("Cubic semigroup has a fixed-offset witness at "+n);
      row.pure_cubic++;
    } else if(!unweighted&&!weighted)row.other_failures++;
  }
  return {limit,byRow,totals:Object.fromEntries(["tested","pure_cubic","other_failures"].map(k=>
    [k,Object.values(byRow).reduce((s,r)=>s+r[k],0)]))};
}
for(const limit of [1000,10000,100000,1000000])console.log(JSON.stringify(census(limit)));
