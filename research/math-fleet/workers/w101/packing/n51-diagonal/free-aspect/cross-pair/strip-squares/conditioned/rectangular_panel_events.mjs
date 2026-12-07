import {recoverCoordinates} from "../../../../rectangle_interval_squares.mjs";

/** Search all placements of particular, individually rotatable rectangular panels
 * on one square. The first-axis event profile is balanced at every row;
 * complete profiles pass to exact perpendicular-coordinate realization.
 */
export function packPanels(side, panels, budget=2000000) {
  if(!Number.isSafeInteger(side)||side<1||!Number.isSafeInteger(budget)||budget<1)
    throw Error("Invalid square or search budget");
  const pieces=panels.map(([w,h],id)=>({id,u:Math.min(w,h),v:Math.max(w,h)}))
    .sort((a,b)=>b.u-a.u||b.v-a.v||a.id-b.id);
  const n=pieces.length;
  if(n<1||n>30||pieces.some(p=>!Number.isSafeInteger(p.u)||!Number.isSafeInteger(p.v)||p.u<1||p.v>side)
      || pieces.reduce((s,p)=>s+p.u*p.v,0)!==side*side)throw Error("Invalid rectangular inventory");
  const half=n>>1,lowMask=(1<<half)-1,unit=(1n<<BigInt(side+1))-1n;
  function widths(group,reverse) {
    const sum=Array(2**group.length);
    sum[0]=reverse ? 1n<<BigInt(side) : 1n;
    for(let m=1;m<sum.length;m++){
      const bit=m&-m,{u,v}=group[31-Math.clz32(bit)],prev=sum[m^bit];
      sum[m]=reverse ? prev|(prev>>BigInt(u))|(prev>>BigInt(v))
        : (prev|(prev<<BigInt(u))|(prev<<BigInt(v)))&unit;
    }
    return sum;
  }
  const low=widths(pieces.slice(0,half),false),high=widths(pieces.slice(half),true);
  const offsets=Array.from({length:side+1},(_,i)=>BigInt(side-i));
  function possible(remaining,w){return !!(low[remaining&lowMask]&(high[remaining>>>half]>>offsets[w]));}
  const ends=new Int16Array(side+1),trace=[],dead=new Set();
  let nodes=0,profiles=0,geometryNodes=0,cacheHits=0,limited=false,witness=null;
  function next(y,remaining){
    if(++nodes>budget){limited=true;return false;}
    let level=y+1;
    while(level<side&&!ends[level])level++;
    if(level===side){
      if(remaining||ends[side]!==side)return false;
      profiles++;const [xy,cost]=recoverCoordinates(side,side,trace);
      geometryNodes+=cost;if(xy)witness=xy;return !!xy;
    }
    if(!remaining||pieces[31-Math.clz32(remaining&-remaining)].u>side-level)return false;
    let released=0,description="";
    for(let row=level;row<=side;row++)if(ends[row]){
      if(row<side){released+=ends[row];if(!possible(remaining,released))return false;}
      description+=String.fromCharCode(row,ends[row]);
    }
    const key=remaining+"/"+description;
    if(dead.has(key)){cacheHits++;return false;}
    const before=profiles,ok=fill(level,ends[level],remaining,0);
    if(!ok&&!limited&&profiles===before&&dead.size<300000)dead.add(key);
    return ok;
  }
  function fill(y,gap,remaining,from){
    if(!gap)return next(y,remaining);
    const later=remaining&(-1<<from);
    if(!later||!possible(later,gap))return false;
    for(let bits=later;bits;bits&=bits-1){
      const bit=bits&-bits,j=31-Math.clz32(bit),{id,u,v}=pieces[j];
      if(u>gap||u>side-y)continue;
      // Transpose the whole board to make one distinguished piece have
      // width u; square panels need only one orientation.
      const widths=j===0||u===v?[u]:[u,v];
      for(const w of widths){
        const h=u+v-w;if(w>gap||y+h>side)continue;
        ends[y+h]+=w;trace.push([id,y,w,h]);
        if(fill(y,gap-w,remaining^bit,j+1))return true;
        trace.pop();ends[y+h]-=w;
        if(limited)return false;
      }
    }
    return false;
  }
  fill(0,side,2**n-1,0);
  return {status:witness?"witness":limited?"partial":"excluded",nodes,profiles,geometryNodes,cacheHits,witness};
}
