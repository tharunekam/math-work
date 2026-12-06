// Select a complete raw-oblong dissection independently in each geometric
// h by 2h rectangle of an already tiled square. Every choice is an actual
// rectangle with unique labels. Joint selection enforces global uniqueness.
export function groupDominoInventories(hexes, bound = 280) {
  const chunks=Math.ceil(bound / 16);
  const area=Array.from({length:chunks},()=>new Uint32Array(65536));
  for (let word=1;word<65536;word++) {
    const least=word&-word, pos=31-Math.clz32(least);
    for (let chunk=0;chunk<chunks;chunk++) {
      const k=chunk*16+pos+1;
      area[chunk][word]=area[chunk][word^least]+k*(k+1);
    }
  }
  const bySide=new Map();
  for (const hex of new Set(hexes)) {
    const mask=BigInt("0x"+hex);
    let m=mask, total=0, i=0;
    while(m) {total+=area[i++][Number(m&65535n)];m>>=16n;}
    const side=Math.sqrt(total/2);
    if (!Number.isSafeInteger(side) || side<1 || side>bound) throw Error("Invalid domino area");
    if (!bySide.has(side)) bySide.set(side,[]);
    bySide.get(side).push(mask);
  }
  return bySide;
}

export function assignDominoRegions(sizes, target, domains) {
  const instances = sizes.map((s, i) => ({s,i,options:(domains.get(s)??[]).filter(m=>(m&target)===m)}));
  const stats={nodes:0,empty:0,uncovered:0,privateLabel:0};
  let chosen=Array(sizes.length).fill(0n);
  function search(left, need) {
    stats.nodes++;
    if (!left.length) return need===0n;
    const rows=[];
    let total=0n;
    for (const {s,i,options} of left) {
      const valid=options.filter(m=>(m&need)===m);
      if (!valid.length) {stats.empty++;return false;}
      const union=valid.reduce((a,m)=>a|m,0n);
      rows.push({s,i,options:valid,union});total|=union;
    }
    if (total!==need) {stats.uncovered++;return false;}
    const suffix=Array(rows.length+1).fill(0n);
    for(let i=rows.length-1;i>=0;i--)suffix[i]=suffix[i+1]|rows[i].union;
    let previous=0n,best=0;
    for (let i=0;i<rows.length;i++) {
      const privateBits=need&~(previous|suffix[i+1]);
      previous|=rows[i].union;
      if(privateBits)rows[i].options=rows[i].options.filter(m=>(m&privateBits)===privateBits);
      if (!rows[i].options.length) {stats.privateLabel++;return false;}
      if (rows[i].options.length<rows[best].options.length) best=i;
    }
    const item=rows[best], next=rows.filter((_,i)=>i!==best);
    for (const m of item.options) {
      chosen[item.i]=m;
      if (search(next,need^m)) return true;
    }
    chosen[item.i]=0n;return false;
  }
  const ok=search(instances,target);
  if(ok){
    let seen=0n;
    for(let i=0;i<sizes.length;i++){
      const m=chosen[i];
      if(!m||(m&seen)||!domains.get(sizes[i]).includes(m))throw Error("Invalid group choice");
      seen|=m;
    }
    if(seen!==target)throw Error("Partial coverage");
  }
  return {status:ok?"WITNESS":"EXHAUSTED",initial:instances.map(x=>x.options.length),
    stats,choices:ok?chosen.map(m=>m.toString(16)):[]};
}
