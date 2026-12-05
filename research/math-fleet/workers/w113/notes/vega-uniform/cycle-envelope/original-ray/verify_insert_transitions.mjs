export function verifyTrees() {
  const rows = [300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392];
  const high = 481;
  const edge = (i,j) => (rows[i] >> j) & 1;
  const member = (m,i) => (m >> i) & 1;
  function originalState(m,p) {
    const count = [0,0,0,0,0,0,0];
    for (let i=0;i<13;i++) if (member(m,i)) {
      const h = member(high,i);
      count[h ? 0 : 1]++;
      count[h ? 5 : 6] += edge(p,i);
      for (let j=0;j<i;j++) if (member(m,j) && edge(i,j))
        count[h && member(high,j) ? 2 : h || member(high,j) ? 3 : 4]++;
    }
    return count;
  }
  function insert(s,p,i,m) {
    const out=s.slice(), h=member(high,i);
    let inside=0, outside=0;
    for (let j=0;j<13;j++) if (member(m,j) && edge(i,j)) {
      if (member(high,j)) inside++; else outside++;
    }
    out[h ? 0 : 1]++;
    out[h ? 2 : 3] += inside;
    out[h ? 3 : 4] += outside;
    out[h ? 5 : 6] += edge(p,i);
    return out;
  }
  const records=[];
  for (let p=0;p<13;p++) {
    const masks=new Set(), middle=new Set(), groups=new Set();
    let splits=0, skips=0, upperJoins=0, middleJoins=0;
    function walk(n,m,s) {
      if (JSON.stringify(s)!==JSON.stringify(originalState(m,p))) throw Error('incorrect original state');
      if (n===8) middle.add(m);
      if (n===4) groups.add(m);
      if (n===0) { if (masks.has(m)||member(m,p)) throw Error('repeated policy'); masks.add(m);return; }
      const i=n-1;
      walk(i,m,s);
      if (i===p) {skips++;return;}
      splits++;
      if (n>8) upperJoins++; else if(n>4) middleJoins++;
      walk(i,m+(1<<i),insert(s,p,i,m));
    }
    walk(13,0,Array(7).fill(0));
    if(masks.size!==4096||splits!==4095) throw Error('missing original endpoint');
    records.push({pivot:p,policies:masks.size,splits,skips,root_binary_joins:upperJoins,
      middle_binary_joins:middleJoins,middle_files:middle.size,leaf_groups_of_16:Math.ceil(groups.size/16)});
  }
  return {graph_rows:rows,cycle_mask:high,pivots:records,total_policies:records.reduce((s,r)=>s+r.policies,0),
    verified_insert_transitions:records.reduce((s,r)=>s+r.splits,0),verified_skip_transitions:records.reduce((s,r)=>s+r.skips,0)};
}

process.stdout.write(JSON.stringify(verifyTrees(), null, 2) + "\n");
