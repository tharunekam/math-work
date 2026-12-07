function sets(row) {
  const A=new Set(row),D=new Map(),S=new Set(),triples=new Set();
  for(let i=0;i<row.length;i++)for(let j=0;j<=i;j++){
    S.add(row[i]+row[j]);if(i!==j)D.set(row[i]-row[j],row[i]);
    for(let k=0;k<=j;k++)triples.add(row[i]+row[j]+row[k]);
  }
  if(triples.size!==row.length*(row.length+1)*(row.length+2)/6)throw Error('B3');
  return {A,D,S};
}
function audit(row) {
  const {D,S}=sets(row),sorted=[...S].sort((a,b)=>a-b);
  const cuts=[...new Set([...row,...sorted])].sort((a,b)=>a-b);
  let correct=0,established=0,allShifts=0;
  for(const H of cuts){
    const U=sorted.filter(t=>t<=H),dist=new Map();
    for(let i=0;i<U.length;i++)for(let j=0;j<i;j++){const d=U[i]-U[j];dist.set(d,(dist.get(d)||0)+1);}
    const N=row.filter(a=>a<=H-row[0]).length,F=row.filter(a=>a<=H-row[1]).length;
    let peak=0;
    for(const [d,r] of dist){
      peak=Math.max(peak,r);
      if(D.has(d)){if(r!==row.filter(x=>x<=H-D.get(d)).length)throw Error('native count');}
      else if(3*r>2*N+1)throw Error('bad nonnative count at cut');
      allShifts++;
    }
    if(3*F>2*N+1)established++;
    if(F!==peak)throw Error('wrong all-cut maximum');correct++;
  }
  return {rank:row.length,cuts:cuts.length,qualifyingCuts:established,exactMaximumCuts:correct,checkedShiftCounts:allShifts};
}
function main() {
  const rows=[[0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566,3313,3722,5090,5665,7016],
    [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],
    [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]];
  let exhaustive=0,cutoffs=0;
  for(let mask=0;mask<(1<<13);mask++){
    const a=Array.from({length:13},(_,i)=>i).filter(i=>mask&(1<<i));if(a.length<2)continue;
    const t=new Set();for(let i=0;i<a.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++)t.add(a[i]+a[j]+a[k]);
    if(t.size!==a.length*(a.length+1)*(a.length+2)/6)continue;
    exhaustive++;
    for(let H=0;H<=25;H++){
      const S=[...sets(a).S].filter(s=>s<=H),C=new Map();let peak=0;
      for(let i=0;i<S.length;i++)for(let j=0;j<i;j++){const d=Math.abs(S[i]-S[j]),v=1+(C.get(d)||0);C.set(d,v);peak=Math.max(peak,v);}
      if(peak!==a.filter(x=>x+a[1]<=H).length)throw Error('small cutoff');cutoffs++;
    }
  }
  return {exhaustiveRows:exhaustive,exhaustiveCutoffs:cutoffs,largeRows:rows.flatMap(row=>[audit(row),audit(row.map(x=>x+37))])};
}
if(typeof process!=='undefined'&&process.argv)console.log(JSON.stringify(main(),null,2));