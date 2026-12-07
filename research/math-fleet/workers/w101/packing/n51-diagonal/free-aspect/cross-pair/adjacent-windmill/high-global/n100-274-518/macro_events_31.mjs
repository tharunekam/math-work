/** Exact vertical event projection and independent x-coordinate recovery for
 * a fully prescribed collection of up to 31 rigid, freely rotatable rectangles. */
function recoverX(side,trace,canStart=null){
  const skyline=new Uint16Array(side),used=new Set(),placed=[];let nodes=0;
  function go(rem){
    nodes++;if(!rem)return true;
    let y=side,x=0;for(let i=0;i<side;i++)if(skyline[i]<y){y=skyline[i];x=i;}
    let stop=x+1;while(stop<side&&skyline[stop]===y)stop++;
    const key=rem+':'+String.fromCharCode(...skyline);if(used.has(key))return false;
    for(let m=rem;m;m&=m-1){
      const bit=m&-m,i=31-Math.clz32(bit),[id,start,w,h]=trace[i];
      if(start!==y||x+w>stop||(canStart&&!canStart(id,w,x)))continue;
      for(let a=x;a<x+w;a++)skyline[a]+=h;placed.push([id,x,y,w,h]);
      if(go(rem^bit))return true;
      placed.pop();for(let a=x;a<x+w;a++)skyline[a]-=h;
    }
    used.add(key);return false;
  }
  const found=go(2**trace.length-1);return {solution:found?placed:null,nodes};
}
function macroEvents(side,input,{cap=Infinity,first=0,last=Infinity,stripeFactory=null,reflectLargest=false,eventGateFactory=null,positionFactory=null}={}){
  const boxes=input.slice().sort((a,b)=>b[1]-a[1]||b[2]-a[2]),n=boxes.length;
  if(n<1||n>31||!Number.isSafeInteger(side)||side<=0||boxes.some(([id,a,b])=>
    !Number.isInteger(a)||!Number.isInteger(b)||a<1||b<a||b>side)||
    new Set(boxes.map(p=>p[0])).size!==n||boxes.reduce((s,p)=>s+p[1]*p[2],0)!==side*side)
    throw Error('Invalid closed square macro inventory');
  const stripe=stripeFactory?stripeFactory(side,boxes):null;let stripeRejected=0;
  const dirs=boxes.map(([id,a,b],i)=>a===b||i===0?[[a,b]]:[[a,b],[b,a]]);
  const eventGate=eventGateFactory?.(boxes,dirs);
  const positions=positionFactory?.(side,boxes,dirs);
  const index=new Map(boxes.map((box,i)=>[box[0],i]));
  let positionRejected=0;
  const half=n>>1,loMask=(1<<half)-1,full=2**n-1,bitsCap=(2n<<BigInt(side))-1n;
  function subsetTable(start,end,backward){
    const rows=Array(2**(end-start));rows[0]=backward?1n<<BigInt(side):1n;
    for(let m=1;m<rows.length;m++){
      const bit=m&-m,i=start+31-Math.clz32(bit),old=rows[m^bit];let acc=old;
      for(const [w]of dirs[i])acc|=backward?old>>BigInt(w):old<<BigInt(w);
      rows[m]=acc&bitsCap;
    }
    return rows;
  }
  const low=subsetTable(0,half,false),high=subsetTable(half,n,true);
  function can(rem,width){return width>=0&&width<=side&&Boolean(low[rem&loMask]&(high[rem>>>half]>>BigInt(side-width)));}
  const count=Array.from({length:n+1},()=>new Float64Array(side+1));count[n][0]=1;
  for(let i=n-1;i>=0;i--)for(let x=0;x<=side;x++){
    count[i][x]=count[i+1][x];for(const [w]of dirs[i])if(w<=x)count[i][x]+=count[i+1][x-w];
  }
  const ends=new Int32Array(side+1),trace=[],dead=new Set;let solution=null,visits=0,complete=0,
    xNodes=0,ordinal=0,attempted=0,capped=false,prunes=0,maxDepth=0,cacheHits=0;
  function fill(y,gap,rem,start){
    if(!gap)return event(y,rem);
    if(start===n||!can(rem&(-1<<start),gap))return false;
    for(let i=start;i<n;i++){
      const bit=1<<i;if(!(rem&bit))continue;
      for(const [w,h]of dirs[i]){
        if(w>gap||y+h>side||(reflectLargest&&i===0&&2*y>side-h))continue;
        if(positions&&!positions.permits(1,i,h,y)){positionRejected++;continue;}
        ends[y+h]+=w;trace.push([boxes[i][0],y,w,h]);
        if(fill(y,gap-w,rem^bit,i+1))return true;trace.pop();ends[y+h]-=w;if(capped)return false;
      }
    }return false;
  }
  function event(y,rem){
    if(++visits>cap){capped=true;return false;}maxDepth=Math.max(maxDepth,trace.length);
    let charge=null;
    if(stripe){charge=stripe(rem,trace);if(!charge.possible){stripeRejected++;return false;}}
    let next=y+1;while(next<side&&!ends[next])next++;
    if(next===side){if(rem||ends[side]!==side)return false;
      complete++;const r=recoverX(side,trace,positions?(id,w,x)=>positions.permits(0,index.get(id),w,x):null);xNodes+=r.nodes;solution=r.solution;return Boolean(solution);}
    if(!rem)return false;
    if(boxes[31-Math.clz32(rem&-rem)][1]>side-next){prunes++;return false;}
    let sum=0,key=rem+':'+next+':'+(charge?charge.xMask+'/'+charge.knownY+':':'');
    for(let p=next;p<=side;p++)if(ends[p]){key+=String.fromCharCode(p,ends[p]);
      if(p<side){sum+=ends[p];if(!can(rem,sum)){prunes++;return false;}}}
    if(dead.has(key)){cacheHits++;return false;}
    if(eventGate&&!eventGate.apply(next,rem,ends,can)){prunes++;return false;}
    const old=complete,ok=fill(next,ends[next],rem,0);
    if(!ok&&!capped&&old===complete&&dead.size<300000)dead.add(key);return ok;
  }
  function bottom(start,gap,rem){
    if(!gap){ordinal++;attempted++;return event(0,rem);}
    for(let i=start;i<n;i++)for(const [w,h]of dirs[i]){
      if(w>gap)continue;const ways=count[i+1][gap-w];if(!ways)continue;
      if(ordinal>=last)return false;if(ordinal+ways<=first){ordinal+=ways;continue;}
      if(positions&&!positions.permits(1,i,h,0)){positionRejected++;ordinal=Math.min(last,ordinal+ways);continue;}
      ends[h]+=w;trace.push([boxes[i][0],0,w,h]);
      if(bottom(i+1,gap-w,rem^(1<<i)))return true;
      trace.pop();ends[h]-=w;if(capped)return false;
    }return false;
  }
  const found=bottom(0,side,full);
  return {side,count:n,first,last:Number.isFinite(last)?last:null,available:count[0][side],attempted,
    nextUnexamined:ordinal-(capped||found?1:0),status:found?'witness':capped?'partial':'excluded',
    visits,prunes,stripeRejected,complete,xNodes,maxDepth,cacheHits,solution,...(positions?{positionRejected}:{}),...(eventGate?{eventGate:eventGate.stats}:{})};
}
export {macroEvents};
