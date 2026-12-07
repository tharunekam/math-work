/** Independently check the decisions, physical omission rows, and equality boards. */
export function verifyForest(pages, winners) {
  const full=(1n<<90n)-1n, end=(1n<<23n)-1n, seen=new Set(), roots=new Set();
  const totals={roots:0,nodes:0,packingLeaves:0,containmentLeaves:0,largestPacking:0,equalityBoards:winners.length};
  function pop(x){let n=0;for(;x;x&=x-1n)n++;return n;}
  function available(on,off){
    let banned=off;
    for(let d=1n;d<=29n;d++){
      const back=on>>d,forward=on<<d;
      banned|=(back&(on>>(2n*d))&(on>>(3n*d))) | (forward&back&(on>>(2n*d))) |
        ((on<<(2n*d))&forward&back) | ((on<<(3n*d))&(on<<(2n*d))&forward);
    }
    return full&~banned;
  }
  for(const raw of winners){
    const word=BigInt(raw);
    if(word<0n||word>full||pop(word)!==40||pop(word&end)!==14||pop(word>>67n)!==14)throw Error('wrong equality word');
    for(let d=1n;d<30n;d++)if(word&(word>>d)&(word>>(2n*d))&(word>>(3n*d)))throw Error('nonfree word');
  }
  if(new Set(winners).size!==winners.length)throw Error('duplicate winner');
  for(const page of pages)for(const row of page){
    const seed=BigInt(row.lo)|(BigInt(row.hi)<<67n);
    const key=String(seed);if(key!==row.seed||roots.has(key))throw Error('root mismatch');roots.add(key);
    const authorized=new Set(winners.filter(v=>(BigInt(v)&end)===BigInt(row.lo)&&(BigInt(v)>>67n)===BigInt(row.hi)));
    if(row.answers.length!==authorized.size||row.answers.some(w=>!authorized.has(w)))throw Error('root answers');
    totals.roots++;
    function verify(tree,on,off){
      totals.nodes++;
      if('site' in tree){
        if(!Number.isInteger(tree.site)||tree.site<0||tree.site>=90)throw Error('split');
        const bit=1n<<BigInt(tree.site);
        verify(tree.omitted,on,off|bit);verify(tree.taken,on|bit,off);return;
      }
      let live=available(on,off);
      if('word' in tree){
        if(!authorized.has(tree.word)||(BigInt(tree.word)&live)!==live)throw Error('containment');
        seen.add(tree.word);totals.containmentLeaves++;return;
      }
      if(pop(live)>39+tree.pack.length)throw Error('unpaid leaf');
      for(const [a,d] of tree.pack){
        if(!Number.isInteger(a)||!Number.isInteger(d)||a<0||d<=0||a+3*d>=90)throw Error('row');
        let edge=0n;for(let i=0;i<4;i++)edge|=1n<<BigInt(a+i*d);
        if(edge&~(on|live))throw Error('packing overlap or unavailable residual');
        live&=~edge;
      }
      totals.packingLeaves++;totals.largestPacking=Math.max(totals.largestPacking,tree.pack.length);
    }
    verify(row.tree,seed,0n);
  }
  if(roots.size!==144||seen.size!==winners.length)throw Error('incomplete roots or winners');
  return totals;
}