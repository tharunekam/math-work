function verifyDeletion() {
  const subsets=(length,offset=0)=>Array.from({length:2**length},(_,m)=>
    Array.from({length},(_,i)=>i+offset).filter((_,i)=>(m>>i)&1));
  function diff(xs) {
    const upper=new Map();
    for (let j=0;j<xs.length;++j) for (let i=0;i<j;++i) {
      const t=xs[j]-xs[i];
      if (upper.has(t)) return null;
      upper.set(t,xs[j]);
    }
    return upper;
  }
  function prune(q,forbidden) {
    const pairs=diff(q),removed=new Set();
    for (const t of forbidden) if (pairs.has(t)) removed.add(pairs.get(t));
    const r=q.filter(x=>!removed.has(x)),after=diff(r);
    if (!after || removed.size>forbidden.length || forbidden.some(t=>after.has(t))) throw Error('invalid pruning');
    return r;
  }
  const all=subsets(10),sidon=all.filter(q=>diff(q)!==null);
  let tests=0,glued=0;
  for (const q of sidon) for (const d of all) {prune(q,d);++tests;}
  for (const p of subsets(6).filter(q=>diff(q)!==null))
    for (const q of subsets(6,11).filter(q=>diff(q)!==null)) {
      const r=prune(q,[...diff(p).keys()]);
      if (!diff(p.concat(r)) || q.length>r.length+p.length*(p.length-1)/2) throw Error('gluing');
      ++glued;
    }
  return {sidon_subsets_in_0_to_9:sidon.length,forbidden_subsets:all.length,forbidden_difference_tests:tests,separated_block_pair_tests:glued,result:'pass'};
}
console.log(JSON.stringify(verifyDeletion(),null,2));
