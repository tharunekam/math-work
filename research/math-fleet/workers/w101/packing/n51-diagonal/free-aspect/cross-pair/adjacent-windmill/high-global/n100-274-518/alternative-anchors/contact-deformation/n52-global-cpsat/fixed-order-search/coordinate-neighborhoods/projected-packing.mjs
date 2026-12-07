export function projectedPacking(labels, side, hints, radius, options = {}) {
  const sides = Array.isArray(side) ? side : [side,side];
  if (sides.length !== 2 || sides.some(s => !Number.isSafeInteger(s) || s <= 0)) throw Error("Invalid board dimensions");
  if (labels.reduce((area,k)=>area+k*(k+1),0)!==sides[0]*sides[1]) throw Error("Inventory area mismatch");
  side = Math.max(...sides);
  const range=(a,b)=>{a=Math.max(0,a);b=Math.min(side-1,b);return b<a?0n:((1n<<BigInt(b-a+1))-1n)<<BigInt(a)};
  const size=(i,r,axis)=>labels[i]+(axis===0?r:1-r);
  const n=labels.length, top=1n<<BigInt(side), limit=(top<<1n)-1n;
  const crosses = [];
  for (const length of new Set(labels.flatMap(k => [k, k + 1]))) {
    crosses[length] = Array.from({length:side}, (_,pos) => range(pos - length + 1,pos));
  }
  const tileBits = labels.map((_,i) => 1n << BigInt(i));
  const domains=[0,1].map(axis=>labels.map((k,i)=>[0,1].map(r=>range(hints[i][axis+1]-radius,
    Math.min(hints[i][axis+1]+radius,sides[axis]-size(i,r,axis))))));
  if (options.initialDomains) {
    for (let a=0;a<2;a++) for (let i=0;i<n;i++) for (let r=0;r<2;r++) {
      domains[a][i][r] &= BigInt("0x" + options.initialDomains[a][i][r]);
    }
  }
  const events=[],record=!!options.record;
  const pathCaches=[new Map(),new Map()];
  function update(axis,i,r,bits,rule){
    const before=domains[axis][i][r];const after=before&bits;
    if(before===after)return false;
    domains[axis][i][r]=after;
    pathCaches[1-axis].clear();
    if(record)events.push({axis,i,r,rule,removed:(before^after).toString(16)});
    return true;
  }
  const stats={rounds:0, stripTests:0, originRevisions:0,pairRevisions:0,rotationRevisions:0};
  const pairChecks=options.pairs!==false;
  function sync(){
    let changed=false;
    for(let i=0;i<n;i++){
      for(let r=0;r<2;r++)if(!domains[0][i][r]||!domains[1][i][r]){
        for(let a=0;a<2;a++)if(update(a,i,r,0n,["orientation"])){stats.rotationRevisions++;changed=true}
      }
      if(!domains[0][i][0]&&!domains[0][i][1])return {error:{type:"emptyTile",i}};
    }
    return{changed};
  }
  const ext=b=>[b===0n?side:(b&-b).toString(2).length-1,b.toString(2).length-1];
  function pairs(){
    const limits=domains.map(group=>group.map(pair=>pair.map(ext)));
    let changed=false;
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){
      for(let r=0;r<2;r++)if(domains[0][i][r]&&domains[1][i][r]){
        for(let axis=0;axis<2;axis++){
          const other=1-axis;let possible=0n;
          for(let t=0;t<2;t++)if(domains[0][j][t]&&domains[1][j][t]){
            const [loI,hiI]=limits[other][i][r], [loJ,hiJ]=limits[other][j][t];
            if(loI+size(i,r,other)<=hiJ || loJ+size(j,t,other)<=hiI){
              possible=limit;break;
            }
            const [low,high]=limits[axis][j][t];
            possible |= range(0,high-size(i,r,axis)) | range(low+size(j,t,axis),side-1);
          }
          if(update(axis,i,r,possible,["nonoverlap",j])){stats.pairRevisions++;changed=true}
        }
      }
    }
    return changed;
  }
  function buildLineGraph(transverse, canCover) {
    const side=sides[transverse];
    const incoming = Array.from({length:side+1},()=>[]);
  for (let i=0;i<n;i++) for (let r=0;r<2;r++) {
    if (!canCover[i][r]) continue;
    const span = size(i,r,transverse), origins = domains[transverse][i][r].toString(2);
    for (let p=0;p<origins.length;p++) if (origins[origins.length-1-p]==="1") {
      incoming[p+span].push([p,i,r]);
    }
  }
  const reachable=new Uint8Array(side+1),avoidable=Array(side+1).fill(0n);
  reachable[0]=1;
  avoidable[0]=(1n << BigInt(n)) - 1n;
  for (let end=1;end<=side;end++) {
    for (const [start,i] of incoming[end]) if (reachable[start]) {
      reachable[end]=1;
      avoidable[end]|=avoidable[start]&~tileBits[i];
    }
  }
  if (!reachable[side]) return {feasible:false};
  const reverse=new Uint8Array(side+1);
  reverse[side]=1;
  const supports=Array.from({length:n},()=>[0n,0n]);
  for (let end=side;end>0;end--) if(reverse[end]) {
    for (const [start,i,r] of incoming[end]) if(reachable[start]) {
      reverse[start]=1;
      supports[i][r]|=1n<<BigInt(start);
    }
  }

    return {feasible:true, supports, avoidable:avoidable[side]};
  }

  function pathConsistency(axis,line) {
    const transverse=1-axis;
    const canCover=labels.map((_,i)=>[0,1].map(r=>
      Boolean(domains[axis][i][r]&crosses[size(i,r,axis)][line]) && Boolean(domains[transverse][i][r])));
    let firstMask=0n,secondMask=0n;
    for(let i=0;i<n;i++) {
      if(canCover[i][0])firstMask|=tileBits[i];
      if(canCover[i][1])secondMask|=tileBits[i];
    }
    const key=String(firstMask)+"/"+String(secondMask);
    const cache=pathCaches[axis];
    let graph=cache.get(key);
    if(!graph){graph=buildLineGraph(transverse,canCover);cache.set(key,graph);}
    if(!graph.feasible)return{error:{type:"linePath",axis,pos:line}};
    const {supports,avoidable}=graph;
  let changed=false;
  for (let i=0;i<n;i++) for(let r=0;r<2;r++) {
    const mask=crosses[size(i,r,axis)][line];
    const required=(avoidable&tileBits[i])===0n;
    if (required && update(axis,i,r,mask,["mandatoryPathTile",line])) changed=true;
    if (!supports[i][r] && update(axis,i,r,~mask,["noPathEdge",line])) changed=true;
    if (domains[axis][i][r] && !(domains[axis][i][r]&~mask)) {
      if(update(transverse,i,r,supports[i][r],["pathStart",axis,line]))changed=true;
    }
  }
  return {changed};
}
function signedCoordinateEdge(axis, cut, attainable) {
  const target=cut===0?sides[1-axis]:cut===sides[axis]?-sides[1-axis]:0;
  const startBit=cut<sides[axis]?1n<<BigInt(cut):0n,groups=[];
  for(let i=0;i<n;i++){
    const terms=new Set();
    for(let r=0;r<2;r++)if(domains[1-axis][i][r]){
      const d=domains[axis][i][r],len=size(i,r,axis),weight=size(i,r,1-axis),endBit=cut>=len?1n<<BigInt(cut-len):0n;
      if(d&startBit)terms.add(weight);
      if(d&endBit)terms.add(-weight);
      if(d&~(startBit|endBit))terms.add(0);
    }
    if(!terms.size)return{error:{type:"emptyTile",i}};
    groups.push([...terms]);
  }
  const support=attainable(groups,target);
  if(!support)return{error:{type:"edgeBalance",axis,pos:cut,target}};
  let changed=false;
  for(let i=0;i<n;i++)for(let r=0;r<2;r++){
    const len=size(i,r,axis),weight=size(i,r,1-axis),endBit=cut>=len?1n<<BigInt(cut-len):0n;
    let possible=0n;
    if(support[i].has(weight))possible|=startBit;
    if(support[i].has(-weight))possible|=endBit;
    if(support[i].has(0))possible|=~(startBit|endBit);
    if(update(axis,i,r,possible,["edgeBalance",cut]))changed=true;
  }
  return{changed};
}
  function shifted(bits,allowed,k,reverse){
    let out=allowed&1?bits:0n;
    if(allowed&2)out |= reverse? bits>>BigInt(k):bits<<BigInt(k);
    if(allowed&4)out |= reverse? bits>>BigInt(k+1):bits<<BigInt(k+1);
    return out&limit;
  }
  let changed=true;
  let failure=null;
  while(changed&&!failure){
    changed=false;stats.rounds++;
    const a=sync();if(a.error){failure=a.error;break}changed ||= !!a.changed;
    if(pairChecks&&pairs())changed=true;
    const b=sync();if(b.error){failure=b.error;break}changed ||= !!b.changed;
    for(let axis=0;axis<2&&!failure;axis++){
      if(options.signedSupports){
        for(let cut=0;cut<=sides[axis];cut++){
          const edge=signedCoordinateEdge(axis,cut,options.signedSupports);
          if(edge.error){failure=edge.error;break}
          if(edge.changed)changed=true;
        }
        if(failure)break;
      }
      for(let pos=0;pos<sides[axis];pos++){
        const top=1n<<BigInt(sides[1-axis]);
        if (options.endpointPaths) {
          const paths = pathConsistency(axis, pos);
          if (paths.error) { failure = paths.error; break; }
          if (paths.changed) changed = true;
        }
        stats.stripTests++;
        const allowed=new Uint8Array(n),pref=[1n];
        for(let i=0;i<n;i++){
          for(let r=0;r<2;r++)if(domains[1-axis][i][r]){
            const d=domains[axis][i][r],cross=crosses[size(i,r,axis)][pos];
            if(d&~cross)allowed[i]|=1;
            if(d&cross)allowed[i]|=size(i,r,1-axis)===labels[i]?2:4;
          }
          pref.push(shifted(pref[i],allowed[i],labels[i],false));
        }
        if(!(pref[n]&top)){failure={type:"strip",axis,pos,allowed:Array.from(allowed),sumSet:pref[n].toString(16)};break}
        let suffix=top;
        for(let i=n-1;i>=0;i--){
          const emptyOK=!!(pref[i]&suffix);
          for(let r=0;r<2;r++)if(domains[axis][i][r]){
            const positiveOK=!!((pref[i]<<BigInt(size(i,r,1-axis)))&suffix);
            const cross=crosses[size(i,r,axis)][pos];
            const supported=(emptyOK?~cross:0n)|(positiveOK?cross:0n);
            if(update(axis,i,r,supported,["strip",pos])){stats.originRevisions++;changed=true}
          }
          suffix=shifted(suffix,allowed[i],labels[i],true);
        }
      }
    }
  }
  return{status:failure?"excluded":"open",failure,stats,events,domains:domains.map(g=>g.map(p=>p.map(b=>b.toString(16))))};
}

