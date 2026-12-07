// Each entry records all possible prefix widths before one specified tile
// in a fully occupied row span. The other labels may lie on its left, right,
// or outside the span. Orientations are independent until both axes meet.
function buildLineTable(labels,limit) {
 const n=labels.length;if(n>30)throw Error("at most 30 labels");
 const unit=[0n];for(let z=1;z<=limit+1;z++)unit.push((unit[z-1]<<1n)|1n);
 const without=[];
 for(let omit=0;omit<n;omit++){const pairs=Array(limit+1).fill(0n);pairs[0]=1n;
  for(let j=0;j<n;j++)if(j!==omit){const k=labels[j],short=BigInt(k),long=BigInt(k+1);
   for(let d=limit-k;d>=0;d--){const bits=pairs[d];if(!bits)continue;
    pairs[d+k]|=bits|(bits<<short);if(d+k<limit)pairs[d+k+1]|=bits|(bits<<long);}}
  without.push(pairs);}
 const cache=new Map();function span(d){if(cache.has(d))return cache.get(d);
  const origins=[],masks=without;let required=0,feasible=d===0;
  for(let i=0;i<n;i++){const k=labels[i],a=d>=k?masks[i][d-k]:0n,b=d>k?masks[i][d-k-1]:0n;
   origins.push(a,b);feasible||=!!(a||b);if(!masks[i][d])required|=1<<i;}
  const result={origins,required:feasible?required:0,feasible};cache.set(d,result);return result;}
 return {span,unit,size:n};}
function projectTwoAxes(width,height,initial,labels,table) {
 const n=labels.length,{unit}=table;
 const statistics={generatedBlocks:0,labelPlacements:0};const fail=(reason)=>({feasible:false,reason,statistics});
 function lines(horizontal){const length=horizontal?width:height,depth=horizontal?height:width;
  const boxes=initial.map(t=>horizontal?[t[1],t[2],t[3],t[4]]:[t[2],t[1],t[4],t[3]]);
  const cuts=[...new Set([0,depth,...boxes.flatMap(q=>[q[1],q[1]+q[3]])])].sort((a,b)=>a-b);
  const slabs=[],ranges=Array.from({length:n},()=>[0,depth]);
  for(let z=0;z+1<cuts.length;z++){const lo=cuts[z],hi=cuts[z+1],origins=Array(2*n).fill(0n);
   const blocks=boxes.filter(q=>q[1]<=lo&&q[1]+q[3]>lo).map(q=>[q[0],q[0]+q[2]]).sort((a,b)=>a[0]-b[0]);blocks.push([length,length]);
   const requirements=[];let end=0,must=0;
   for(const [a,b]of blocks){if(a<end)throw Error("fixed tile overlap");if(a>end){const options=table.span(a-end);
     if(!options.feasible||(must&options.required))return null;must|=options.required;
     for(let i=0;i<2*n;i++)origins[i]|=options.origins[i]<<BigInt(end);
     if(options.required)requirements.push({lo:end,options});}end=b;}
   for(const p of requirements)for(let req=p.options.required;req;){const bit=req&-req,i=31-Math.clz32(bit);req^=bit;
    ranges[i][0]=Math.max(ranges[i][0],hi);ranges[i][1]=Math.min(ranges[i][1],lo);
    for(let e=0;e<=1;e++)origins[2*i+e]=p.options.origins[2*i+e]<<BigInt(p.lo);}
   slabs.push({lo,hi,origins});}
  return {slabs,ranges};}
 const H=lines(true),V=lines(false);if(!H||!V)return fail("line inventory");
 function windows(plan,depth,normal,code){const bound=plan.ranges[code>>1],lo=Math.max(0,bound[0]-normal),hi=Math.min(depth-normal,bound[1])+1;if(lo>=hi)return [];
  const cuts=[...new Set([lo,hi,...plan.slabs.flatMap(s=>[s.lo-normal+1,s.hi]).filter(x=>x>lo&&x<hi)])].sort((a,b)=>a-b),out=[];
  for(let j=0;j+1<cuts.length;j++){const a=cuts[j],b=cuts[j+1];let origins=-1n;for(const s of plan.slabs)if(s.lo<a+normal&&s.hi>a){origins&=s.origins[code];if(!origins)break;}
   if(origins)out.push({lo:a,hi:b,mask:unit[b-a]<<BigInt(a),origins});}return out;}
 const items=new Map();
 for(let i=0;i<n;i++){const k=labels[i],variants=[];
  for(let e=0;e<2;e++){const w=k+e,h=k+1-e,rows=windows(H,height,h,2*i+e),cols=windows(V,width,w,2*i+1-e),possibilities=[];
   for(const r of rows)for(const c of cols){const x=r.origins&c.mask,y=c.origins&r.mask;if(x&&y)possibilities.push({x,y,xlo:c.lo,xhi:c.hi,ylo:r.lo,yhi:r.hi});}
   statistics.generatedBlocks+=possibilities.length;variants.push(possibilities);}
  if(!variants.some(q=>q.length))return fail("label "+k);
  items.set(k,variants);}
 function allowed(k,x,y,w,h){const a=items.get(k)[w-k];if(!a)return false;return a.some(r=>x>=r.xlo&&x<r.xhi&&y>=r.ylo&&y<r.yhi&&(r.x&(1n<<BigInt(x)))&&(r.y&(1n<<BigInt(y))));}
 return {feasible:true,statistics,items,allowed};}

export {buildLineTable,projectTwoAxes};
