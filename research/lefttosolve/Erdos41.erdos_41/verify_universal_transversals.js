function verifyUniversalTransversals() {
  function b3(row) {
    if (new Set(row).size!==row.length) return false;
    const values=new Set();
    for(let i=0;i<row.length;i++) for(let j=i;j<row.length;j++) for(let k=j;k<row.length;k++) {
      const v=row[i]+row[j]+row[k];
      if(values.has(v))return false;
      values.add(v);
    }
    return true;
  }
  function shadows(row) {
    const sums=new Set(),pairs=[];
    for(let i=0;i<row.length;i++) for(let j=i;j<row.length;j++) {
      pairs.push(row[i]+row[j]);
      for(let k=j;k<row.length;k++) sums.add(row[i]+row[j]+row[k]);
    }
    return {row,sums,pairs};
  }
  function clear(shadow,x) {
    if(shadow.row.includes(x)||shadow.sums.has(3*x))return false;
    if(shadow.row.some(a=>shadow.sums.has(2*x+a)))return false;
    return !shadow.pairs.some(p=>shadow.sums.has(x+p));
  }
  const initial=[0,1,4,13,32],target=7,seeds=[[0,7],[2,5,12],[0,1,4,13],[8,19,35]];
  if(!b3(initial)||seeds.some(f=>!b3(f)))throw Error('bad initial data');
  const row=initial.slice(),pairs=[];
  let u=Math.floor((row.at(-1)-target)/2)+1, tested=0;
  for(let j=0;j<12;j++) {
    const world=[...new Set([...row,...seeds.flat()])];
    const mask=shadows(world);
    for(;;u++) {
      tested++;
      const x=target+2*u,y=target+3*u;
      if(x<=Math.max(...seeds.flat())||!clear(mask,x)||!clear(mask,y)||!b3([...row,x,y]))continue;
      pairs.push([x,y]);row.push(x,y);u++;break;
    }
  }
  let checks=0;
  for(const f of seeds)for(let b=0;b<2**pairs.length;b++) {
    const donor=pairs.map((pair,i)=>pair[(b>>i)&1]);
    if(!b3([...f,...donor]))throw Error('inadmissible transversal '+[f,b]);
    checks++;
  }
  const donor0=pairs.map((pair,i)=>pair[i%2]);
  let disparity=0,largest=0;const tagged=new Set(donor0);
  for(const a of pairs.flat().sort((a,b)=>a-b)){
    disparity+=tagged.has(a)?1:-1;largest=Math.max(largest,Math.abs(disparity));
  }
  if(largest>2)throw Error('unexpected rank imbalance');
  return {command:'node verify_universal_transversals.js',order:3,initial,target,seeds,pairs,
    tested_parameters:tested,full_transversals_checked:checks,rank_discrepancy:largest,
    total_sites:row.length,height:Math.max(...row)};
}
console.log(JSON.stringify(verifyUniversalTransversals(),null,2));
