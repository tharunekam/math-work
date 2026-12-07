export function areaWindowSupport(labels, board, initial, windows, options={}) {
  const dims=Array.isArray(board)?board:[board,board];
  const domains=initial.map(g=>g.map(pair=>pair.map(h=>BigInt("0x"+h))));
  const coords=domains.map(g=>g.map(pair=>pair.map(bits=>{
    const out=[];for(let i=0;bits;i++,bits>>=1n)if(bits&1n)out.push(i);return out;
  })));
  const size=(i,r,a)=>labels[i]+(a===0?r:1-r);
  const overlap=(x,n,lo,hi)=>Math.max(0, Math.min(x+n,hi)-Math.max(x,lo));
  const cache=[new Map(),new Map()];
  function intervals(axis,lo,hi){
    const key=lo+","+hi;
    if(cache[axis].has(key))return cache[axis].get(key);
    const values=labels.map((_,i)=>[0,1].map(r=>{
      const ps=coords[axis][i][r],n=size(i,r,axis);
      if(!ps.length)return null;
      const minimum=Math.min(overlap(ps[0],n,lo,hi),overlap(ps.at(-1),n,lo,hi));
      let maximum=0;
      for(const p of ps)maximum=Math.max(maximum,overlap(p,n,lo,hi));
      return [minimum,maximum];
    }));
    cache[axis].set(key,values);return values;
  }
  const allowed=domains.map(g=>g.map(pair=>pair.slice())),events=[];
  let tests=0,changed=false;
  for(const window of windows){
    const [left,right,bottom,top]=window;
    if(left<0||right>dims[0]||bottom<0||top>dims[1]||right<=left||top<=bottom)throw Error("Invalid cell window");
    const area=(right-left)*(top-bottom),spans=[intervals(0,left,right),intervals(1,bottom,top)];
    const min=[],max=[];let compulsory=0,possible=0;tests++;
    for(let i=0;i<labels.length;i++){
      let low=Infinity,high=-1;
      for(let r=0;r<2;r++){
        const x=spans[0][i][r],y=spans[1][i][r];if(!x||!y)continue;
        low=Math.min(low,x[0]*y[0]);high=Math.max(high,x[1]*y[1]);
      }
      if(high<0)return{status:"excluded",failure:{type:"emptyTile",i},events,tests};
      min.push(low);max.push(high);compulsory+=low;possible+=high;
    }
    if(compulsory>area||possible<area)return{status:"excluded",failure:{type:"window",window,area,compulsory,possible},events,tests};
    if(!options.prune)continue;
    for(let i=0;i<labels.length;i++){
      const minOthers=compulsory-min[i],maxOthers=possible-max[i];
      if(minOthers+max[i]<=area&&maxOthers+min[i]>=area)continue;
      for(let axis=0;axis<2;axis++)for(let r=0;r<2;r++){
        const cross=spans[1-axis][i][r];if(!cross)continue;
        const low=window[2*axis],high=window[2*axis+1],n=size(i,r,axis);
        let invalid=0n;
        for(const p of coords[axis][i][r]){
          const q=overlap(p,n,low,high);
          if(minOthers+q*cross[0]>area||maxOthers+q*cross[1]<area)invalid|=1n<<BigInt(p);
        }
        invalid &= allowed[axis][i][r];
        if(!invalid)continue;
        allowed[axis][i][r]&=~invalid;changed=true;
        events.push({axis,i,r,window,removed:invalid.toString(16)});
      }
    }
  }
  return{status:"open",tests,changed,events,domains:allowed.map(g=>g.map(p=>p.map(b=>b.toString(16))))};
}

export function chooseAreaWindows(dims,step,hints=[]){
  const [width,height]=Array.isArray(dims)?dims:[dims,dims];
  const cuts=d=>{const s=new Set([0,d,Math.floor(d/2)]);for(let p=step;p<d;p+=step)s.add(p);return [...s].sort((a,b)=>a-b);};
  const xs=cuts(width),ys=cuts(height),out=new Map();
  const add=(x,u,y,v)=>{if(x>=0&&x<u&&u<=width&&y>=0&&y<v&&v<=height){const t=[x,u,y,v];out.set(t.join("/"),t);}};
  for(const x of xs)for(const y of ys){add(0,x,0,y);add(x,width,0,y);add(0,x,y,height);add(x,width,y,height);}
  for(const [k,x,y,w,h]of hints){
    for(const d of [0,Math.floor(k/2),k]){
      add(Math.max(x-d,0),Math.min(x+w+d,width),Math.max(0,y-d),Math.min(y+h+d,height));
    }
  }
  return [...out.values()];
}

export function verifyAreaWindow(labels, board, initial, result) {
  const dims=Array.isArray(board)?board:[board,board],n=labels.length;
  const positions=initial.map((g,a)=>g.map(pair=>pair.map(hex=>{
    const bits=BigInt("0x"+hex),out=[];for(let x=0;x<dims[a];x++)if(bits&(1n<<BigInt(x)))out.push(x);return out;
  })));
  const bounds=new Map();
  function countWindow(window){
    const key=window.join("/");
    if(bounds.has(key))return bounds.get(key);
    const [x0,x1,y0,y1]=window,lo=[],hi=[],segments=[];
    for(let i=0;i<n;i++){
      const axisLengths=[];
      for(let r=0;r<2;r++){
        const perAxis=[];
        for(let a=0;a<2;a++){
          const end=a===0?x1:y1,start=a===0?x0:y0,extent=labels[i]+(a===0?r:1-r);
          const difference=new Map();
          for(const p of positions[a][i][r]){
            let count=0;for(let cell=start;cell<end;cell++)if(p<=cell&&cell<p+extent)count++;
            difference.set(p,count);
          }
          perAxis.push(difference);
        }
        axisLengths.push(perAxis);
      }
      let lower=Infinity,upper=-1;
      for(const [xs,ys]of axisLengths){
        if(!xs.size||!ys.size)continue;
        // The two coordinate lists are independent in this relaxation.
        const a=[...new Set(xs.values())],b=[...new Set(ys.values())];
        for(const x of a)for(const y of b){const area=x*y;lower=Math.min(lower,area);upper=Math.max(upper,area);}
      }
      if(upper<0)throw Error("Unexpected empty input tile in window proof");
      lo.push(lower);hi.push(upper);segments.push(axisLengths);
    }
    const saved={lo,hi,segments,low:lo.reduce((a,b)=>a+b,0),high:hi.reduce((a,b)=>a+b,0),area:(x1-x0)*(y1-y0)};
    bounds.set(key,saved);return saved;
  }
  const kept=initial.map(g=>g.map(p=>p.map(h=>BigInt("0x"+h))));let removed=0;
  for(const e of result.events){
    const b=countWindow(e.window),[s,t]=b.segments[e.i][e.r],here=e.axis===0?s:t,other=e.axis===0?t:s;
    const bits=BigInt("0x"+e.removed);
    if(!bits||(bits&kept[e.axis][e.i][e.r])!==bits)throw Error("Impossible deletion");
    for(const [p,v]of here)if(bits&(1n<<BigInt(p))){
      for(const w of new Set(other.values())){
        if(b.low-b.lo[e.i]+v*w<=b.area&&b.high-b.hi[e.i]+v*w>=b.area)throw Error("A deleted coordinate satisfies the window bounds");
      }
      removed++;
    }
    kept[e.axis][e.i][e.r]&=~bits;
  }
  if(result.status==="excluded"){
    if(result.failure.type==="window"){const b=countWindow(result.failure.window);if(b.low<=b.area&&b.high>=b.area)throw Error("Window can meet the target area");}
    else if(result.failure.type==="emptyTile"){const i=result.failure.i;if([0,1].some(r=>positions[0][i][r].length&&positions[1][i][r].length))throw Error("Input tile can be placed");}
    else throw Error("Unidentified area contradiction");
  }else if(JSON.stringify(kept.map(g=>g.map(p=>p.map(v=>v.toString(16)))))!==JSON.stringify(result.domains))throw Error("Window result domains differ");
  return {windowsReplayed:bounds.size,removed};
}
