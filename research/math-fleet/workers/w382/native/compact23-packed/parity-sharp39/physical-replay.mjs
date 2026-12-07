/** Replay each program literally on zero-based sites 0..89. Return all accepted terminals. */
export function replaySharpPlans(plans, maximizers) {
  const wanted = new Set(maximizers.map(x => BigInt(x.whole).toString()));
  const found = new Set();
  const bit = Array.from({length: 90}, (_,i) => 1n << BigInt(i));
  function clean(w) {
    for (let d=1n; d<=29n; ++d)
      if (w & (w >> d) & (w >> (2n*d)) & (w >> (3n*d))) return false;
    return true;
  }
  function decoded(left, code) {
    if (code >= 4096) {
      const i=code-4096;
      if (i<45 || i>=90) throw Error("bad singleton");
      return [i];
    }
    const a=Math.floor(code/32), d=code%32;
    if (!d || a+3*d>=90) throw Error("bad progression");
    const g=[0,1,2,3].map(k=>a+k*d).filter(i=>!(left & bit[i]));
    if (g.length!==2 || g.some(i=>i<45)) throw Error("bad exclusive pair");
    return g;
  }
  const results=[];
  for (const plan of plans) {
    const left=BigInt(plan.word), groups=[];
    let code=BigInt(plan.program);
    while(code){ groups.push(decoded(left, Number(code % 8192n))); code /= 8192n; }
    const sites=groups.flat().sort((a,b)=>a-b);
    if(sites.length!==45 || sites.some((x,i)=>x!==45+i)) throw Error("not a partition");
    let nodes=0, hits=0;
    function visit(i, need, word) {
      nodes++;
      if (!need) {
        const key=word.toString();
        if(!wanted.has(key) || found.has(key)) throw Error("unexpected or duplicate board");
        found.add(key);
        hits++;
        return;
      }
      if(groups.length-i<need) return;
      if(groups.length-i>need) visit(i+1,need,word);
      for(const j of groups[i]) {
        const v=word|bit[j];
        if(clean(v)) visit(i+1,need-1,v);
      }
    }
    visit(0,16,left);
    if(nodes!==plan.nodes) throw Error("search accounting mismatch for "+plan.word);
    results.push({word:plan.word,nodes,hits});
  }
  if(wanted.size!==2 || found.size!==2) throw Error("missing attainer");
  for(const key of wanted) {
    const w=BigInt(key);
    if(!clean(w)) throw Error("invalid attainer");
    for(let i=0;i<90;i++)if(!(w&bit[i]) && clean(w|bit[i])) throw Error("attainer extends");
  }
  return results;
}
