/** Close a prescribed inventory under guillotine joins of certified rectangles.
 * A rectangle may be turned by 90 degrees. It joins any earlier rectangle
 * with a common side and a disjoint set of labels, producing one larger
 * rectangle inside the target bounds. Counting dimensions and inventory
 * suffices because all possible later joins depend only on these values.
 */
export function rectangleClosure(side, target, leaves, limit=1000000, collect=false) {
  if(!Number.isSafeInteger(side)||side<1||target<=0n)throw Error("Invalid target");
  const sizes=Array.from({length:target.toString(2).length},(_,i)=>(i+1)*(i+2));
  const areas=new Map();
  function area(m) {
    if(areas.has(m))return areas.get(m);
    let v=0;
    for(let x=m,k=0;x;x>>=1n,k++)if(x&1n)v+=sizes[k];
    areas.set(m,v);
    return v;
  }
  if(area(target)!==side*side)throw Error("Wrong target area");
  const states=[],seen=new Map(), groups=Array.from({length:side+1},()=>[]);
  let limited=false,win=-1,comparisons=0,successfulJoins=0;
  function add(w,h,m,proof) {
    const u=Math.min(w,h),v=Math.max(w,h);
    if(u<1||v>side||!m||(m&~target))return;
    const key=u+"/"+v+"/"+m.toString(16);
    if(seen.has(key))return;
    if(states.length>=limit){limited=true;return;}
    if(area(m)!==u*v)throw Error("Wrong rectangle area");
    const index=states.length;
    seen.set(key,index);states.push({u,v,m,proof});
    if(m===target&&u===side&&v===side)win=index;
  }
  for(let i=0;i<leaves.length;i++) {
    const [w,h,hex]=leaves[i];add(w,h,BigInt("0x"+hex),{leaf:i});
  }
  const terminals=states.length;
  for(let i=0;i<states.length&&win<0&&!limited;i++){
    const a=states[i],orientations=a.u===a.v?[[a.u,a.v]]:[[a.u,a.v],[a.v,a.u]];
    for(const [common,span] of orientations) {
      for(const [j,other] of groups[common]) {
        comparisons++;
        if(other+span>side)continue;
        const b=states[j];if(a.m&b.m)continue;
        successfulJoins++;
        add(common,span+other,a.m|b.m,{left:i,right:j,height:common});
      }
    }
    for(const [common,span] of orientations)groups[common].push([i,span]);
  }
  function recipe(i) {
    const r=states[i],p=r.proof;
    if("leaf" in p)return {terminal:leaves[p.leaf]};
    return {width:r.u,height:r.v,mask:r.m.toString(16),joinHeight:p.height,
      left:recipe(p.left),right:recipe(p.right)};
  }
  return {status:win>=0?"witness":limited?"partial":"excluded",terminals,
    states:states.length,comparisons,successfulJoins,
    ...(collect?{rectangles:states.map((s,i)=>[s.u,s.v,s.m.toString(16),recipe(i)])}:{}),
    ...(win>=0?{recipe:recipe(win)}:{})};
}
