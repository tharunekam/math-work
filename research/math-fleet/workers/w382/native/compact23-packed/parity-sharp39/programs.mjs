/** Construct and replay grouping programs on the physical right half, using fixed occupied sites. */
export function sharpPrograms(words, contacts) {
  const rows=[];
  const accepted=new Set(contacts.map(w=>BigInt(w)));
  for(const number of words){
    const word=BigInt(number),rules=Array.from({length:45},()=>[]),pairs=[],forced=new Set();
    for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
      const all=[a,a+d,a+2*d,a+3*d],left=all.filter(i=>i<45);
      if(left.some(i=>!(word&(1n<<BigInt(i)))))continue;
      const r=all.filter(i=>i>=45).map(i=>i-45);
      if(r.length===0)throw Error('invalid dense profile');
      if(r.length===1)forced.add(r[0]);
      if(r.length===2)pairs.push([r[0],r[1],32*a+d]);
      for(const i of r)rules[i].push(r.filter(j=>j!==i).reduce((w,j)=>w|(1n<<BigInt(j)),0n));
    }
    const usable=pairs.filter(([i,j])=>!forced.has(i)&&!forced.has(j));
    const deg=Array(45).fill(0);for(const [i,j] of usable){deg[i]++;deg[j]++;}
    let best=Infinity,bestGroups=null,validPrograms=0;
    const bit=Array.from({length:45},(_,i)=>1n<<BigInt(i));let rng=735871;
    const rand=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/4294967296;};
    for(let round=0;round<36;round++){
      const used=new Set(forced),groups=Array.from(forced).sort((a,b)=>a-b).map(i=>[[i],4096+45+i]);
      const edges=usable.map(e=>[e,Math.min(deg[e[0]],deg[e[1]])+((round%3)?rand()*6:0)]).sort((a,b)=>a[1]-b[1]);
      let matched=[];
      for(const [[i,j,code]] of edges)if(!used.has(i)&&!used.has(j)){used.add(i);used.add(j);matched.push([[i,j],code]);}
      for(let i=0;i<45;i++)if(!used.has(i))matched.push([[i],4096+45+i]);
      const scored=matched.map(g=>[g,g[0].reduce((n,i)=>n+deg[i]+0.015*rules[i].length,0)/g[0].length+(round?rand()*5:0)]);
      scored.sort((a,b)=>b[1]-a[1]);groups.push(...scored.map(x=>x[0]));
      let nodes=0,limit=Math.min(best,550000),stopped=false;
      function visit(idx,k,w){
        if(++nodes>limit){stopped=true;return;}
        if(k===0){const full=word|(w<<45n);if(!accepted.has(full))throw Error('unlisted 39-point board');return;}
        if(groups.length-idx<k)return;
        if(groups.length-idx>k){visit(idx+1,k,w);if(stopped)return;}
        for(const j of groups[idx][0]){
          if(rules[j].some(b=>(w&b)===b))continue;
          visit(idx+1,k-1,w|bit[j]);if(stopped)return;
        }
      }
      visit(0,16,0n);
      if(!stopped){validPrograms++;if(nodes<best){best=nodes;bestGroups=groups;}}
    }
    if(!bestGroups)throw Error('unreplayed '+number);
    const flat=bestGroups.flatMap(g=>g[0]).sort((a,b)=>a-b);
    if(flat.length!==45||flat.some((j,i)=>i!==j))throw Error('bad partition');
    const plan=bestGroups.reduceRight((n,g)=>(n<<13n)|BigInt(g[1]),0n);
    rows.push({word:number,program:'0x'+plan.toString(16),nodes:best,forced:forced.size,groups:bestGroups.length,validPrograms});
  }
  return rows;
}
