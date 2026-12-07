/** Enumerate unordered disjoint square inventories on two fixed areas. The
 * union must contain every raw-only label and avoid all compulsory macro labels.
 * A per-label index finds the shortest compatible candidate list for the
 * outstanding requirement before applying the complete intersection tests.
 */
export function forEachCompatiblePair(first,second,full,required,forbidden,sameArea,emit) {
  let a=first.filter(m=>m<=full&&!(m&forbidden));
  let b=sameArea?a:second.filter(m=>m<=full&&!(m&forbidden));
  const unionA=a.reduce((u,m)=>u|m,0n), unionB=b.reduce((u,m)=>u|m,0n);
  const stats={eligibleA:a.length,eligibleB:b.length,tested:0,accepted:0};
  if((required&~(unionA|unionB))!==0n)return stats;
  const mustA=required&~unionB,mustB=required&~unionA;
  a=a.filter(m=>(m&mustA)===mustA);b=b.filter(m=>(m&mustB)===mustB);
  if(!sameArea&&a.length>b.length)[a,b]=[b,a];
  const bits=[];
  for(let mask=required;mask;mask&=mask-1n)bits.push(mask&-mask);
  const columns=bits.map(bit=>({bit,rows:b.filter(m=>m&bit)}));
  columns.sort((i,j)=>i.rows.length-j.rows.length);
  for(const x of a){
    const missing=required&~x;
    const shortest=columns.find(c=>c.bit&missing);
    for(const y of shortest?shortest.rows:b){
      if(sameArea&&y<=x)continue;
      stats.tested++;
      if((x&y)||(y&missing)!==missing)continue;
      stats.accepted++;
      if(emit(x,y))return stats;
    }
  }
  return stats;
}