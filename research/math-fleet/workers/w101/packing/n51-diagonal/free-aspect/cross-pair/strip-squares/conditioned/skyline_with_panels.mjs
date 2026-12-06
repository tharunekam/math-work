/** Pack a square with prescribed individual rectangles and optional certified
 * composite rectangles. The individual choices keep every raw layout in scope.
 * A nonempty skyline valley has a cell immediately above a filled cell and
 * immediately to the right of a filled cell. Its covering tile must start
 * exactly at that corner. Every raw completion survives this branching rule.
 */
export function skylineWithPanels(side, singles, panels, budget=100000) {
  if(!Number.isSafeInteger(side)||side<1||!Number.isSafeInteger(budget)||budget<1)
    throw Error("Invalid skyline parameters");
  const units=new Map(), shapes=[],byMask=new Map();let full=0n,total=0;
  for(const [u,v,h] of singles){
    const b=BigInt("0x"+h);
    if(!b||(b&(b-1n))||(b&full)||!Number.isSafeInteger(u)||!Number.isSafeInteger(v)||u<1||v<u||v>side)
      throw Error("Invalid individual rectangle");
    full|=b;units.set(b,[u,v]);total+=u*v;
  }
  if(total!==side*side)throw Error("Invalid inventory area");
  const seen=new Set();
  for(const [index,row] of [...singles,...panels].entries()){
    const [u,v,h]=row,m=BigInt("0x"+h),key=u+"/"+v+"/"+h;
    if(seen.has(key))continue;seen.add(key);
    if(!m||(m&~full)||u<1||v<u||v>side)throw Error("Invalid composite bounds");
    let area=0,count=0;
    for(let rest=m;rest;rest&=rest-1n){const [a,b]=units.get(rest&-rest);area+=a*b;count++;}
    if(area!==u*v)throw Error("Composite area mismatch");
    for(const [w,t] of u===v?[[u,v]]:[[u,v],[v,u]])shapes.push({w,h:t,m,index,count});
    byMask.set(m,count);
  }
  const lengthLimit=(1n<<BigInt(side+1))-1n,oneAt=Array.from({length:side+1},(_,i)=>1n<<BigInt(i));
  const widthCache=new Map(),dead=new Set();
  const heights=new Uint16Array(side),trace=[];let nodes=0,cacheHits=0,lineRejects=0,deadCorners=0,limited=false;
  function widths(mask) {
    const saved=widthCache.get(mask);if(saved!==undefined)return saved;
    let possible=1n;
    for(let left=mask;left;left&=left-1n){
      const [u,v]=units.get(left&-left);possible=(possible|possible<<BigInt(u)|possible<<BigInt(v))&lengthLimit;
    }
    if(widthCache.size<40000)widthCache.set(mask,possible);
    return possible;
  }
  function find(mask){
    if(nodes>=budget){limited=true;return false;}nodes++;
    if(!mask)return true;
    const key=mask.toString(36)+"/"+String.fromCharCode(...heights);
    if(dead.has(key)){cacheHits++;return false;}
    const lengths=widths(mask),levels=new Set(),runs=[];
    for(let x=0;x<side;){
      const y=heights[x],start=x;while(x<side&&heights[x]===y)x++;
      runs.push([start,x,y]);levels.add(y);
      if(!(lengths&oneAt[side-y])){lineRejects++;return false;}
    }
    // At this level the unfilled horizontal components must each be sums of
    // raw tile widths. Actual raw dimensions in different components may be
    // chosen independently by this necessary test.
    for(const y of levels){
      if(y===side)continue;
      let span=0;
      for(const [a,b,h] of runs){
        if(h<=y){span+=b-a;continue;}
        if(span&&!(lengths&oneAt[span])){lineRejects++;return false;}span=0;
      }
      if(span&&!(lengths&oneAt[span])){lineRejects++;return false;}
    }
    let best=null;
    for(let j=0;j<runs.length;j++){
      const [a,b,y]=runs[j],left=j?runs[j-1][2]:side,right=j+1<runs.length?runs[j+1][2]:side;
      if(y>=left||y>=right)continue;
      const candidates=[];
      for(const p of shapes){
        if(p.w>b-a||y+p.h>side||(p.m&~mask))continue;
        if(trace.length===0&&p.w>p.h)continue;
        const widthFit=p.w===b-a?4:0,heightFit=Number(y+p.h===left)+Number(y+p.h===right);
        candidates.push([p,12*p.count+widthFit+3*heightFit+(p.w*p.h)/(side*side)]);
      }
      if(!candidates.length){deadCorners++;return false;}
      if(!best||candidates.length<best.options.length)best={a,b,y,options:candidates};
    }
    if(!best)throw Error("No skyline valley");
    const {a,y,options}=best;
    options.sort((p,q)=>q[1]-p[1]);
    for(const [p] of options){
      heights.fill(y+p.h,a,a+p.w);trace.push([p.index,a,y,p.w,p.h]);
      if(find(mask^p.m))return true;
      trace.pop();heights.fill(y,a,a+p.w);
      if(limited)return false;
    }
    if(dead.size<100000)dead.add(key);return false;
  }
  const found=find(full);
  return {status:found?"witness":limited?"partial":"excluded",nodes,cacheHits,lineRejects,deadCorners,coordinates:found?trace:null};
}
