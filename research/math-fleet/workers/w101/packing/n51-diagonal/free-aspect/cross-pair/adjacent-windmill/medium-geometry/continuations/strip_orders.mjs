/** Decide whether a prescribed partial vertical schedule can tile every strip so far.
 * A gap opens between surviving active rectangles. Each newly starting rectangle
 * has an exact width and must be assigned, in order, to exactly one such gap.
 * Unknown is conservative and can only result from the per-call budget. */
export function stripOrders(schedule,side,cutoff,budget=600) {
  const starts=new Map(),hs=[];
  for(let i=0;i<schedule.length;i++) {
    const [k,s,w,h]=schedule[i];
    if(s>cutoff)continue;
    if(!starts.has(s)){starts.set(s,[]);hs.push(s);}
    starts.get(s).push(i);
    if(s+h<=cutoff&&!starts.has(s+h)){starts.set(s+h,[]);hs.push(s+h);}
  }
  hs.sort((a,b)=>a-b);
  let nodes=0,limited=false;
  function at(j,active) {
    if(j===hs.length)return true;
    const y=hs[j], fresh=starts.get(y), holes=[],pattern=[];
    if(j===0){holes.push(side);pattern.push(-1);}
    else {
      let gap=0;
      for(const i of active){
        const [,s,w,h]=schedule[i];
        if(s+h<=y)gap+=w;
        else{
          if(gap){holes.push(gap);pattern.push(-holes.length);gap=0;}
          pattern.push(i);
        }
      }
      if(gap){holes.push(gap);pattern.push(-holes.length);}
    }
    if(!holes.length)return !fresh.length&&at(j+1,active);
    const total=fresh.reduce((n,i)=>n+schedule[i][2],0);
    if(holes.reduce((a,b)=>a+b,0)!==total)return false;
    // For each gap, exact width must be available from this row's rectangles.
    let widths=1n;
    for(const i of fresh)widths|=widths<<BigInt(schedule[i][2]);
    if(holes.some(g=>!(widths&(1n<<BigInt(g)))))return false;
    const all=(1<<fresh.length)-1,fills=holes.map(()=>[]);
    function fill(gap,remainingWidth,mask){
      if(++nodes>budget){limited=true;return false;}
      if(!remainingWidth){
        if(gap+1<holes.length)return fill(gap+1,holes[gap+1],mask);
        if(mask)return false;
        const next=[];
        for(const p of pattern){if(p>=0)next.push(p);else next.push(...fills[-p-1]);}
        // Root orientations may be mirrored together across the board.
        if(j===0&&next[0]>next.at(-1))return false;
        return at(j+1,next);
      }
      for(let m=mask;m;m&=m-1){
        const bit=m&-m, f=31-Math.clz32(bit),i=fresh[f],w=schedule[i][2];
        if(w>remainingWidth)continue;
        fills[gap].push(i);
        if(fill(gap,remainingWidth-w,mask^bit))return true;
        fills[gap].pop();
        if(limited)return false;
      }
      return false;
    }
    return fill(0,holes[0],all);
  }
  if(!hs.length||hs[0]!==0||schedule.length>30)throw Error('invalid partial oblong schedule');
  const realized=at(0,[]);
  return {status:realized?'realized':limited?'unknown':'impossible',nodes};
}
