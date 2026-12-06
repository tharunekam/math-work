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

export function twoTemplateCases(primitive, upperN = 280, upperDomino = 280) {
  const bySide=new Map();
  for(const source of primitive){
    const base=Math.sqrt(2*source.ks.reduce((a,k)=>a+k*k,0));
    if(!Number.isSafeInteger(base))throw Error("Invalid primitive square area");
    for(let g=1;g*Math.max(...source.ks)<=upperDomino;g++){
      const side=g*base, sizes=source.ks.map(k=>g*k);
      if(!bySide.has(side))bySide.set(side,[]);
      bySide.get(side).push({side,sizes});
    }
  }
  const sides=[...bySide.keys()].sort((a,b)=>a-b), cases=[];
  for(let n=1;n<=upperN;n++){
    const area=n*(n+1)*(n+2)/3;
    if(area%4)continue;
    for(const side of sides){
      if(2*side*side>area)break;
      const other=Math.sqrt(area-side*side);
      if(!Number.isSafeInteger(other)||!bySide.has(other))continue;
      for(const [i,a] of bySide.get(side).entries())for(const [j,b] of bySide.get(other).entries()){
        if(side===other&&j<i)continue;
        const sizes=a.sizes.concat(b.sizes);
        if(Math.max(...sizes)<n)continue;
        if(sizes.reduce((z,h)=>z+(h===1?1:2),0)>n)continue;
        cases.push({n,side,other,a:a.sizes,b:b.sizes});
      }
    }
  }
  return cases;
}

// If a square template completes a previously covered first-board inventory,
// its target must lie in the union of the eligible fillings. Every label common
// to all options in a given region is compulsory there and cannot occur in a
// second region. This prefilter leaves the complete joint assignment as a
// separate, exact test for surviving targets.
export function eligibleMixedShapes(primitive, domains, maximumN=280, maximumH=280) {
  const templates=[];
  for (const [index,source] of primitive.entries()) {
    const size=Math.sqrt(2*source.ks.reduce((sum,k)=>sum+k*k,0));
    if(!Number.isInteger(size))throw Error("nonintegral source");
    for(let factor=1;factor*Math.max(...source.ks)<=maximumH;factor++){
      const heights=source.ks.map(k=>factor*k);
      templates.push({index,factor,side:size*factor,heights});
    }
  }
  const conditions=[];
  for(let n=1;n<=maximumN;n++) {
    const full=(1n<<BigInt(n))-1n, area=n*(n+1)*(n+2)/3;
    if(area%4)continue;
    const local=new Map();
    for(const template of templates){
      const leftArea=area-template.side**2;
      const firstSide=Math.sqrt(leftArea);
      if(!Number.isInteger(firstSide)||firstSide<16||firstSide%2)continue;
      let forced=0n, possible=0n, leastCount=0, fail=false;
      for(const h of template.heights){
        leastCount+=h===1?1:2;
        if(!local.has(h)){
          let union=0n,common=full;
          for(const mask of domains.get(h)??[]) if(mask<=full){union|=mask;common&=mask;}
          local.set(h,{union,common});
        }
        const {union,common}=local.get(h);
        if(!union || (forced&common)){fail=true;break;}
        forced|=common; possible|=union;
      }
      if(fail || leastCount+7>n)continue;
      conditions.push({n,firstSide,template,requiredFirst:(full^possible).toString(16),
        forbiddenFirst:forced.toString(16)});
    }
  }
  return conditions;
}