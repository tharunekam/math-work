/** Classify exact right completions using disjoint include/exclude branches on the residual progression hypergraph. */
export function exactOpposites(words,goal,callback=null){
  const bit=Array.from({length:45},(_,i)=>1n<<BigInt(i)),mask=(1n<<45n)-1n;
  const rows=[];
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++) {
    const all=[a,a+d,a+2*d,a+3*d],l=all.filter(i=>i<45),r=all.filter(i=>i>=45).map(i=>i-45);
    rows.push({left:l.reduce((s,i)=>s|bit[i],0n),right:r.reduce((s,i)=>s|bit[i],0n),points:r});
  }
  function pop(w){let n=0;while(w){w&=w-1n;n++;}return n;}
  function positions(w){const arr=[];while(w){const low=w&-w;arr.push(low.toString(2).length-1);w^=low;}return arr;}
  const results=[];
  for(const value of words){
    const left=BigInt(value),active=rows.filter(e=>(e.left&left)===e.left);
    if(active.some(e=>!e.right))throw Error('invalid fixed support');
    const forced=active.filter(e=>e.points.length===1).reduce((s,e)=>s|e.right,0n),open=mask^forced;
    const dedup=[...new Set(active.filter(e=>e.points.length>1&&!(e.right&forced)).map(e=>e.right))];
    dedup.sort((a,b)=>pop(a)-pop(b));
    const minimal=[];for(const edge of dedup)if(!minimal.some(other=>(edge&other)===other))minimal.push(edge);
    let nodes=0,hits=0;const answers=[];
    function go(known,places,need,constraints){
      nodes++;if(!need){answers.push(known.toString());hits++;return;}
      const n=pop(places);if(n<need)return;
      if(!constraints.length){
        if(n===need){answers.push((known|places).toString());hits++;return;}
        const v=places&-places;go(known|v,places^v,need-1,[]);go(known,places^v,need,[]);return;
      }
      const weights=new Float64Array(45);let used=0n,upper=n;
      for(const c of constraints){
        if(!(c&used)){used|=c;upper--;if(upper<need)return;}
        const size=pop(c),score=size===2?12:size===3?3:1;
        for(const i of positions(c))weights[i]+=score;
      }
      let best=-1,i=-1;for(const j of positions(places))if(weights[j]>best){best=weights[j];i=j;}
      const v=bit[i],rest=places^v,absent=constraints.filter(c=>!(c&v));
      let banned=0n;const present=[];
      for(const c of constraints){const reduced=c&~v;if(!reduced)throw Error('unpropagated singleton');
        if(!(reduced&(reduced-1n)))banned|=reduced;else present.push(reduced);}
      go(known|v,rest&~banned,need-1,present.filter(c=>!(c&banned)));
      go(known,rest,need,absent);
    }
    go(0n,open,goal,minimal);
    answers.sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
    if(new Set(answers).size!==hits)throw Error('non-disjoint result');
    for(const s of answers){const word=BigInt(s),whole=left|(word<<45n);
      if(pop(word)!==goal)throw Error('wrong cardinality');
      for(let d=1n;3n*d<90n;d++)if(whole&(whole>>d)&(whole>>(2n*d))&(whole>>(3n*d)))throw Error('progression in witness');}
    const row={word:value,nodes,forced:pop(forced),edges:minimal.length,count:hits,answers};
    if(callback)callback(row);results.push(row);
  }
  return results;
}
