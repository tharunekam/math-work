/** Finite certificate for both contiguous 23-site end intervals. Each packing leaf
 * lists real progression rows whose remaining unheld sites are pairwise disjoint.
 * A containment leaf names one known equality board. */
export function endForest(tails, winners) {
  const bit=Array.from({length:90},(_,i)=>1n<<BigInt(i));
  const full=(1n<<90n)-1n, edgeMask=(1n<<23n)-1n;
  const pop=w=>{let n=0;for(;w;w&=w-1n)n++;return n;};
  const lines=[];
  for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++)lines.push({a,d,w:bit[a]|bit[a+d]|bit[a+2*d]|bit[a+3*d]});
  function solve(lo,hi,answers){
    const fixed=BigInt(lo)|(BigInt(hi)<<67n), outside=edgeMask|(edgeMask<<67n);
    let initial=full;
    const rules=[];
    for(const {a,d,w} of lines){
      const r=w&~fixed;
      if(!r)throw Error('inconsistent ends');
      if(!(r&(r-1n)))initial&=~r;
      if(!(r&outside))rules.push({a,d,r});
    }
    if(initial & outside & ~fixed) throw Error('outer end is not maximal');
    let nodes=0, packed=0, enclosed=0;
    function visit(on, live, remaining){
      nodes++;
      const maximum=pop(live);
      if(maximum<=39){packed++;return {pack:[]};}
      const winner=answers.find(w=>(w&live)===live);
      if(winner!==undefined){enclosed++;return {word:winner.toString()};}
      const ordered=remaining.map(e=>({...e,rest:e.r&~on})).sort((u,v)=>pop(u.rest)-pop(v.rest));
      let used=0n;
      const rows=[], scores=new Map();
      for(const e of ordered){
        if(!(e.rest&used)){
          used|=e.rest;
          rows.push([e.a,e.d]);
          if(maximum-rows.length<=39){packed++;return {pack:rows};}
        }
        if(pop(e.rest)===2){
          const u=e.rest&-e.rest,v=e.rest^u;
          scores.set(u,(scores.get(u)??0n)|v);scores.set(v,(scores.get(v)??0n)|u);
        }
      }
      let pick=0n,high=-1;
      for(let v=live&~on;v;v&=v-1n){
        const b=v&-v,n=pop(scores.get(b)??0n);
        if(n>high){high=n;pick=b;}
      }
      if(!pick)throw Error('unlisted equality board');
      const next=live&~(scores.get(pick)??0n);
      const omitted=visit(on,live^pick,remaining.filter(e=>!(e.r&pick)));
      const taken=visit(on|pick,next,remaining.filter(e=>!(e.r&~next)));
      return {site:bit.indexOf(pick),omitted,taken};
    }
    const tree=visit(fixed,initial,rules.filter(e=>!(e.r&~initial)));
    return {lo,hi,seed:String(fixed),answers:answers.map(String),nodes,packed,enclosed,tree};
  }
  const data=[], all=winners.map(BigInt);
  for(const lo of tails)for(const hi of tails) data.push(solve(lo,hi,
    all.filter(w=>(w&edgeMask)===BigInt(lo)&&(w>>67n)===BigInt(hi))));
  return data;
}