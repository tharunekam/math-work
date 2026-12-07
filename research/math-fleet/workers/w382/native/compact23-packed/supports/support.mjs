/** Relax certified left halves while preserving their existing physical decision trees. */
export function seedSupports(data, first, stop) {
  const widths = data.partitions;
  const caps = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14];
  const full = (1n << 45n) - 1n;
  const population = w => { let n=0; while (w) { w &= w-1n; n++; } return n; };
  const lookup = new Uint8Array(1 << 16);
  for (let k=1; k<lookup.length; k++) lookup[k] = lookup[k>>1] + (k&1);
  const parts = widths.map(widths => {
    let pos=0;
    return widths.map(k => { const start=pos; pos+=k; return [BigInt(start),Number((1n<<BigInt(k))-1n),caps[k]]; });
  });
  const edges=[];
  for(let d=1;d<=29;d++) for(let a=0;a+3*d<90;a++){
    const sites=[a,a+d,a+2*d,a+3*d];
    for(const x of sites) if(x>=45) {
      let left=0n,right=0n;
      for(const y of sites) if(y!==x) {if(y<45)left |= 1n<<BigInt(y);else right |= 1n<<BigInt(y-45);}
      edges.push([left,right,1n<<BigInt(x-45)]);
    }
  }
  // The 45 right-hand sites are the only sites ever tested in a leaf budget.
  function forbidden(w) {
    let blocked=0n;
    for(let d=1n;d<=29n;d++){
      const lo=w>>d, hi=w<<d, lo2=lo>>d, hi2=hi<<d;
      blocked|=(lo & lo2 & (lo2>>d)) | (hi & lo & lo2) |
        (hi2 & hi & lo) | ((hi2<<d) & hi2 & hi);
    }
    return (blocked>>45n)&full;
  }
  function leavesFor(encoded) {
    let code=BigInt(encoded);
    const leaves=[];
    function parse(required,excluded){
      if(code<=1n)throw Error('truncated decision tree');
      if(code&1n){
        const j=Number(code>>1n & 63n);
        if(j>=45)throw Error('split outside right half');
        code >>= 7n;
        const flag=1n<<BigInt(j);
        parse(required,excluded|flag);
        parse(required|flag,excluded);
      }else{
        const index=Number(code>>1n & 2047n);
        code >>= 12n;
        if(!parts[index])throw Error('unknown partition');
        leaves.push([required,excluded,parts[index]]);
      }
    }
    parse(0n,0n);
    if(code!==1n)throw Error('trailing instructions');
    return leaves;
  }
  const results=[];
  let tests=0,checkedLeaves=0;
  for(let index=first;index<stop;index++){
    const [original,bound,program]=data.rows[index];
    if(bound!==17)continue;
    const fixed=BigInt(original), leaves=leavesFor(program);
    const cache=new Map();
    function check(seed){
      if(cache.has(seed))return cache.get(seed);
      tests++;
      const known=new Map();
      let good=true;
      for(const [on,off,partition] of leaves){
        checkedLeaves++;
        let blocked=known.get(on);
        if(blocked===undefined){blocked=forbidden(seed | on<<45n);known.set(on,blocked);}
        const available=full & ~(blocked|off);
        let total=0;
        for(const [shift,field,cap] of partition){
          const v=Number((available>>shift)&BigInt(field));
          total+=Math.min(cap,lookup[v&65535]+lookup[v>>>16]);
        }
        if(total>bound){good=false;break;}
      }
      cache.set(seed,good);return good;
    }
    if(!check(fixed))throw Error('original row did not verify');
    // Try the least geometrically restrictive sites first, with physical index as tie-breaker.
    const importance=new Uint16Array(45);
    for(const [left,right] of edges)if(right===0n && (left&fixed)===left)
      for(let i=0;i<45;i++)if(left>>BigInt(i)&1n)importance[i]++;
    const physical=Array.from({length:45},(_,i)=>i).filter(i=>fixed>>BigInt(i)&1n);
    const ids=[...physical].sort((a,b)=>importance[a]-importance[b]||a-b);
    let best=fixed;
    for(const order of [ids,physical,physical.slice().reverse()]){
      let seed=fixed;
      for(const i of order){
        const next=seed ^ (1n<<BigInt(i));
        if(check(next))seed=next;
      }
      if(population(seed)<population(best)||(population(seed)===population(best)&&seed<best))best=seed;
    }
    if(!check(best) || (best&fixed)!==best)throw Error('invalid seed');
    for(const i of physical)if((best>>BigInt(i)&1n)&&check(best^(1n<<BigInt(i))))throw Error('nonminimal seed');
    results.push([original,Number(best),leaves.length]);
  }
  return {first,stop,tests,checkedLeaves,results};
}

export function pickSeedCoverage(data, relaxed) {
  const positions=new Map(data.rows.map((r,i)=>[r[0],i]));
  const words=relaxed.map(r=>BigInt(r[0]));
  const options=relaxed.map(([original,seed,leaves])=>{
    const support=BigInt(seed),cover=[];
    for(let i=0;i<words.length;i++) if((words[i]&support)===support)cover.push(i);
    return {index:positions.get(original),original,seed,leaves,cover};
  });
  const open=new Uint8Array(words.length);open.fill(1);
  let remaining=words.length;
  const chosen=[];
  while(remaining){
    let best=0,next;
    for(const candidate of options){
      let count=0;for(const i of candidate.cover)count+=open[i];
      const score=count/(1+candidate.leaves);
      if(score>best){best=score;next=candidate;}
    }
    if(!next)throw Error('no seed for a catalogue member');
    for(const i of next.cover)if(open[i]){open[i]=0;remaining--;}
    chosen.push([next.original,next.seed,next.leaves,next.cover.length]);
  }
  return chosen;
}
