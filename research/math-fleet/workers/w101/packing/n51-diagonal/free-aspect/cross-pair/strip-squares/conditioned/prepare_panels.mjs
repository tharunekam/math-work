/** Build target-sized physical panel seeds, retaining the recursive coordinate recipe. */
export function preparePanels(side,target,rawRectangles,index,rules,bounds,prepare,close,windmills){
  const bd=bounds(rules,target),expand=prepare(bd.retained),leaves=[];
  for(let k=1;k<=target.toString(2).length;k++){const bit=1n<<BigInt(k-1);if(target&bit)leaves.push([k,k+1,bit.toString(16),[2,k]]);}
  const grouped=new Map();
  for(const row of rawRectangles){
    const [u,v,h]=row,m=BigInt("0x"+h);
    if(v>side||(m&~bd.eligible)||!bd.possible(m))continue;
    const key=u+"/"+v;
    if(!grouped.has(key))grouped.set(key,new Map());
    grouped.get(key).set(h,row);
  }
  for(const items of grouped.values()){
    const family=expand([...items.keys()].map(h=>BigInt("0x"+h)),target,bd.eligible,bd.possible);
    for(const m of family.positive){const rec=family.recipe(m),src=items.get(rec.root);
      leaves.push([src[0],src[1],rec.mask,rec.replacements.length?[5,src,rec.replacements]:src[3]]);
    }
  }
  const candidates=index.filter(target).survivors.filter(bd.possible),squares=expand(candidates,target,bd.eligible,bd.possible);
  for(const m of squares.positive){
    let area=0;for(let k=1,b=m;b;k++,b>>=1n)if(b&1n)area+=k*(k+1);
    const s=Math.sqrt(area);if(!Number.isSafeInteger(s))throw Error("Invalid seed square");
    leaves.push([s,s,m.toString(16),[4,squares.recipe(m)]]);
  }
  let rounds=0;
  while(true){
    const cul=close(side,target,leaves,500000,true);
    if(cul.status==="partial")throw Error("Guillotine budget exceeded");
    if(cul.status==="witness")return {rectangles:cul.rectangles,rounds,exact:cul.recipe};
    const extra=windmills(cul.rectangles,side,5000000);
    if(extra.limited)throw Error("Windmill budget exceeded");
    if(!extra.out.length)return {rectangles:cul.rectangles,rounds};
    leaves.push(...extra.out);rounds++;
  }
}

/** Enumerate distinct disjoint rigid-panel decompositions. Replacing each chosen
 * panel by its saved coordinate certificate produces a complete raw oblong square. */
export function panelDecompositions(target,rectangles,limit=16) {
  function pop(m){let n=0;for(;m;m&=m-1n)n++;return n;}
  const all=rectangles.map((r,i)=>({r,i,m:BigInt("0x"+r[2]),count:pop(BigInt("0x"+r[2]))}));
  const pairs=all.filter(x=>x.count>=2);
  const singles=new Map(all.filter(x=>x.count===1).map(x=>[x.m,x.i]));
  let seed=Number(target&4294967295n)>>>0;
  function random(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
  const seen=new Map();
  function add(sequence,oneOnly=false) {
    let remaining=target;const chosen=[];
    for(const x of sequence)if(!(x.m&~remaining)){
      remaining^=x.m;chosen.push(x.i);if(oneOnly)break;
    }
    if(chosen.length===0)return;
    const macroCount=chosen.length;
    for(let m=remaining;m;){const b=m&-m;m^=b;
      const i=singles.get(b);if(i===undefined)throw Error("Missing raw terminal");chosen.push(i);
    }
    if(chosen.length>30)return;
    chosen.sort((i,j)=>rectangles[i][0]-rectangles[j][0]||rectangles[i][1]-rectangles[j][1]||i-j);
    const shape=chosen.map(i=>rectangles[i][0]+"x"+rectangles[i][1]).join("/");
    if(!seen.has(shape))seen.set(shape,{shape,chosen,macroCount});
  }
  const ordered=pairs.slice().sort((a,b)=>b.count-a.count||b.r[0]*b.r[1]-a.r[0]*a.r[1]);
  add(ordered);
  for(const lead of ordered){add([lead,...ordered]);add([lead],true);}
  for(let round=0;round<96;round++){
    const order=pairs.map(v=>[v,random()*(round%2?4:1)+Math.log(v.count)])
      .sort((a,b)=>b[1]-a[1]).map(r=>r[0]);add(order);
  }
  return [...seen.values()].sort((a,b)=>a.chosen.length-b.chosen.length||b.macroCount-a.macroCount||a.shape.localeCompare(b.shape)).slice(0,limit);
}
