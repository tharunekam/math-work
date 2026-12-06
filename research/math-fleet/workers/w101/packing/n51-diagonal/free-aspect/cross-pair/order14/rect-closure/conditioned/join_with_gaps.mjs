/** Join disjoint rectangular oblong packings inside one square. Widths may
 * differ, leaving a measured empty strip. The hull and label mask determine
 * the empty area exactly, so equivalent states may share their first witness. */
export function joinWithGaps(side, target, leaves, wasteBudget, stateLimit) {
  const states=[], seen=new Set(), byWidth=Array.from({length:side+1},()=>[]);
  let best=-1, bestArea=0, budgetReached=false;
  function add(w,h,m,area,how) {
    if (w>side || h>side || w*h-area>wasteBudget) return;
    const a=Math.min(w,h), b=Math.max(w,h), key=a+","+b+","+m.toString(16);
    if(seen.has(key))return;
    if(states.length===stateLimit){ budgetReached=true;return; }
    seen.add(key);
    const i=states.length;
    states.push({w,h,a,b,m,area,how});
    if(area>bestArea){best=i;bestArea=area;}
  }
  for(const [id,[w,h,hex]]of leaves.entries()){
    const m=BigInt("0x"+hex);
    if(!m || m & ~target)throw Error("Invalid source inventory");
    add(w,h,m,w*h,[id]);
  }
  let tests=0;
  for(let i=0;i<states.length&&!budgetReached&&bestArea<side*side;i++){
    const p=states[i];
    for(const [w,h]of p.a===p.b?[[p.a,p.b]]:[[p.a,p.b],[p.b,p.a]]){
      const slack=wasteBudget-(p.a*p.b-p.area);
      for(let width=Math.max(1,w-slack);width<=Math.min(side,w+Math.floor(slack/h));width++){
        for(const [j,otherHeight]of byWidth[width]){
          const q=states[j], H=h+otherHeight;
          if(H>side || (p.m&q.m))continue;
          const W=Math.max(w,width), area=p.area+q.area;
          if(W*H-area>wasteBudget)continue;
          tests++;add(W,H,p.m|q.m,area,[i,j,w,h,width,otherHeight]);
        }
      }
      byWidth[w].push([i,h]);
    }
  }
  function trace(i,width,height,x,y,swapped=false){
    const p=states[i],turn=p.w!==width;
    if((turn ? p.h : p.w)!==width || (turn ? p.w : p.h)!==height)throw Error("Shape mismatch");
    if(p.how.length===1)return [[p.how[0],x,y,swapped?height:width,swapped?width:height]];
    const [l,r,w,h,v,t]=p.how,transpose=swapped!==turn;
    return [...trace(l,w,h,x,y,transpose),...trace(r,v,t,x+(transpose?h:0),y+(transpose?0:h),transpose)];
  }
  const p=states[best];
  return {states:states.length,tests,limited:budgetReached,uncovered:side*side-bestArea,
    remaining:(target^p.m).toString(16),panels:trace(best,p.w,p.h,0,0)};
}
