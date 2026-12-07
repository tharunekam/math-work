const totals = { configurations: 0, pair_distances: 0, by_k: {}, maximum_observed_examples: {}, sharp_two_outsider_examples: [] };
function choose(data, size, start, prefix, visit) {
  if (prefix.length === size) { visit(prefix); return; }
  for (let i=start; i<=data.length-(size-prefix.length); i++) {
    prefix.push(data[i]); choose(data,size,i+1,prefix,visit); prefix.pop();
  }
}
function check(line, outer, metric) {
  const points = [...line.map(x => [x,0]), ...outer], m=line.length, k=outer.length, n=m+k;
  const hist = new Map();
  for (let a=0;a<n;a++) for (let b=a+1;b<n;b++) {
    const d=(points[a][0]-points[b][0])**2+metric*(points[a][1]-points[b][1])**2;
    if (!d) throw Error('coincident sites');
    hist.set(d,1+(hist.get(d)||0)); totals.pair_distances++;
  }
  const f=[...hist.values()].filter(c=>c>n).length, rare=hist.size-f;
  if(f*(f+3-2*k)>k*(k-1)||rare<m-1-f||(k<=1&&f!==0)||(k===2&&f>1)) {
    throw Error(JSON.stringify({line,outer,metric,f,rare}));
  }
  totals.configurations++; const row=totals.by_k[k]||={configurations:0,max_popular:0,min_rare:null};
  row.configurations++; row.max_popular=Math.max(row.max_popular,f); row.min_rare=Math.min(row.min_rare??rare,rare);
  if(f>0&&f>=row.max_popular) totals.maximum_observed_examples[k]={line:line.slice(),outer:outer.map(p=>p.slice()),metric,f,rare};
  return {f,rare,unit4:hist.get(4)||0};
}
for (const metric of [1,3]) {
  const axis=Array.from({length:7},(_,i)=>2*i);
  const pool=[[1,1],[3,1],[5,1],[7,1],[9,1],[11,1],[1,-1],[3,-1],[5,-1],[7,-1],[4,2],[8,-2]];
  for(let m=3;m<=axis.length;m++) choose(axis,m,0,[],line=>{
    for(let k=0;k<=3;k++) choose(pool,k,0,[],outer=>check(line,outer,metric));
  });
}
for(let m=4;m<=60;m++) {
  const line=Array.from({length:m},(_,i)=>2*i);
  const rec=check(line,[[1,1],[5,1]],3);
  if(rec.f!==1||rec.unit4<=m+2)throw Error('sharp family');
  totals.sharp_two_outsider_examples.push({line_sites:m, popular_classes:rec.f, unit_pairs:rec.unit4});
}
console.log(JSON.stringify(totals,null,2));