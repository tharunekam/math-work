/** Search across panel inventories and coordinates simultaneously. Each
 * available rectangle has fixed dimensions and a raw-label bitmask.
 * A chosen panel occupies the first lowest uncovered cell. */
function optionalSkyline(side, input, target, options={}) {
  const {maxPanels=24,nodeLimit=100000,first=0,last=Infinity,hints=[],fixed=[]}=options;
  const all=BigInt('0x'+target),labels=new Map(),worst=side+1;
  for(let k=1;k<=side;k++){const bit=1n<<BigInt(k-1);if(bit&all)labels.set(bit,k);}
  const boxes=input.map(([a,b,h],id)=>({id,a,b,m:BigInt('0x'+h),area:a*b}));
  for(const r of boxes)if(r.m&~all)throw Error('Supplied extraneous panel');
  const order=boxes.slice().sort((a,b)=>b.area-a.area||a.id-b.id);
  const horizon=new Uint16Array(side),limit=(1n<<BigInt(side+1))-1n,cache=new Map(),dead=new Set();
  const layout=[];let nodes=0,areaPrunes=0,coverPrunes=0,cacheHits=0,rootOrdinal=0;
  let stopped=false,solution=null,deepest=0,mostArea=0,closest=[];
  function rawWidths(rem) {
    if(cache.has(rem))return cache.get(rem);
    let reach=1n;
    for(let m=rem;m;m&=m-1n){const k=labels.get(m&-m);
      reach=(reach|(reach<<BigInt(k))|(reach<<BigInt(k+1)))&limit;}
    if(cache.size<30000)cache.set(rem,reach);return reach;
  }
  function skylineFits(rem) {
    const floor=rawWidths(rem),heights=[...new Set(horizon)].filter(y=>y<side).sort((a,b)=>a-b);
    // At each skyline height, each free horizontal interval must be a sum
    // of widths of distinct unused raw rectangles. Individual intervals
    // are considered independently, giving a necessary relaxation.
    for(const y of heights){let run=0;
      for(let x=0;x<=side;x++){if(x<side&&horizon[x]<=y){run++;continue;}
        if(run&&!(floor&(1n<<BigInt(run))))return false;run=0;}}
    return true;
  }
  function lowerBound(rem,allowed,budget) {
    if(budget<1)return false;
    const bundles=new Map(),degree=new Map();
    for(const r of allowed)for(let q=r.m;q;q&=q-1n){const b=q&-q;
      bundles.set(b,(bundles.get(b)||0n)|r.m);degree.set(b,(degree.get(b)||0)+1);}
    const bits=[];for(let m=rem;m;m&=m-1n){const b=m&-m;if(!bundles.has(b))return false;bits.push(b);}
    bits.sort((a,b)=>degree.get(a)-degree.get(b));let blocked=0n,needed=0;
    for(const b of bits)if(!(blocked&b)){if(++needed>budget)return false;blocked|=bundles.get(b);}
    return true;
  }
  function visit(rem,allowed,usedArea) {
    if(++nodes>nodeLimit){stopped=true;return false;}
    if(!rem){solution=layout.map(p=>p.slice());return true;}
    deepest=Math.max(deepest,layout.length);if(usedArea>mostArea){mostArea=usedArea;closest=layout.map(x=>x.slice());}
    if(!skylineFits(rem)){areaPrunes++;return false;}
    if(!lowerBound(rem,allowed,maxPanels-layout.length)){coverPrunes++;return false;}
    const key=rem+'/'+(maxPanels-layout.length)+'/'+String.fromCharCode(...horizon);
    if(dead.has(key)){cacheHits++;return false;}
    let x=0,y=worst;for(let j=0;j<side;j++)if(horizon[j]<y){y=horizon[j];x=j;}
    let end=x+1;while(end<side&&horizon[end]===y)end++;
    const hint=hints.find(p=>p[1]===x&&p[2]===y),candidates=[];
    for(const r of allowed){
      for(const [w,h]of r.a===r.b?[[r.a,r.b]]:[[r.a,r.b],[r.b,r.a]]){
        if(w>end-x||h>side-y)continue;
        candidates.push([r,w,h]);
      }
    }
    if(hint)candidates.sort((a,b)=>Number(b[0].id===hint[0]&&b[1]===hint[3])-Number(a[0].id===hint[0]&&a[1]===hint[3]));
    for(const [r,w,h]of candidates){
      if(layout.length===fixed.length){const ix=rootOrdinal++;if(ix<first)continue;if(ix>=last)break;}
      horizon.fill(y+h,x,x+w);layout.push([r.id,x,y,w,h]);
      if(visit(rem^r.m,allowed.filter(t=>(t.m&r.m)===0n),usedArea+r.area))return true;
      layout.pop();horizon.fill(y,x,x+w);if(stopped)return false;
    }
    if(dead.size<50000)dead.add(key);return false;
  }
  let free=all,seedArea=0;
  for(const p of fixed){
    const [id,x,y,w,h]=p,r=boxes[id];
    if(!r||!Number.isInteger(x)||!Number.isInteger(y)||x<0||y<0||
       x+w>side||y+h>side||!((w===r.a&&h===r.b)||(w===r.b&&h===r.a))||
       (r.m&~free))throw Error('Invalid fixed panel');
    for(let j=x;j<x+w;j++)if(horizon[j]!==y)throw Error('Unsupported fixed panel');
    horizon.fill(y+h,x,x+w);free^=r.m;seedArea+=r.area;layout.push(p.slice());
  }
  visit(free,order.filter(r=>(r.m&~free)===0n),seedArea);
  return {fixed:fixed.length,status:solution?'witness':stopped?'partial':'exhausted-range',maxPanels,first,
    last:Number.isFinite(last)?last:null,next:rootOrdinal-(stopped||solution?1:0),
    nodes,areaPrunes,coverPrunes,cacheHits,deepest,mostArea,closest,solution};
}
export {optionalSkyline};