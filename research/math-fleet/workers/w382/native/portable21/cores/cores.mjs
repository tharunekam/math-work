/** Grow the set of 22-point left profiles covered by one common right-side obstruction. */
export function commonRightCore(lo, hi, origin, oracle, goal) {
  if(lo.length!==hi.length)throw Error("inconsistent columns");
  const bit=Array.from({length:45},(_,i)=>1n<<BigInt(i)),irreplaceable=new Map();
  let core=BigInt(origin),trials=0,nodes=0;
  function coverage(mask) {
    const left=Number(mask&0xffffffffn)>>>0,right=Number(mask>>32n),gains=new Uint32Array(45);let total=0;
    for(let i=0;i<lo.length;i++){
      const a=(left&~lo[i])>>>0,b=right&~hi[i];
      if(!a&&!b){total++;continue;}
      if(!b && (a&(a-1))===0)gains[31-Math.clz32(a)]++;
      else if(!a && (b&(b-1))===0)gains[63-Math.clz32(b)]++;
    }
    return {total,gains};
  }
  const first=oracle(core,goal);
  if(first.word!==null)throw Error('original left profile permits the requested right threshold');
  nodes+=first.nodes;
  while(true){
    const {total,gains}=coverage(core);
    const ids=bit.map((_,i)=>i).filter(i=>(core&bit[i])&&!irreplaceable.has(i)).sort((a,b)=>gains[b]-gains[a]||a-b);
    let changed=false;
    for(const i of ids){
      const test=oracle(core^bit[i],goal);trials++;nodes+=test.nodes;
      if(test.word===null){core^=bit[i];changed=true;break;}
      irreplaceable.set(i,test.word);
    }
    if(!changed) {
      const certified=oracle(core,goal);
      if(certified.word!==null)throw Error('final core is feasible');
      for(const [i,word] of irreplaceable) {
        const w=(BigInt(word)<<45n)|(core^bit[i]);
        let n=0;
        for(let right=BigInt(word);right;right&=right-1n)n++;
        if(n!==goal)throw Error('invalid witness count');
        for(let d=1n;3n*d<90n;d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))throw Error('invalid witness');
      }
      return {origin:String(origin),core:String(core),weight:irreplaceable.size,right_threshold:goal,covered_left_words:total,
        deletion_witnesses:[...irreplaceable.entries()].sort((a,b)=>a[0]-b[0]),construction_trials:trials,
        construction_nodes:nodes,certificate_search_nodes:certified.nodes};
    }
  }
}