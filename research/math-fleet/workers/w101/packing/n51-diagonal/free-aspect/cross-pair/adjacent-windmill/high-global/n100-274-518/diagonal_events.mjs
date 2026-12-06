/** Exact x+y diagonal projection of a prescribed square inventory.
 * A w-by-h rectangle starting at t=x+y has second difference
 * delta[t]-delta[t+w]-delta[t+h]+delta[t+w+h]. Orientation drops out.
 * The square contributes delta[0]-2*delta[side]+delta[2*side].
 * Projection solutions are necessary certificates, not physical packings. */
function diagonalEvents(side,source,{nodeLimit=200000,first=0,last=Infinity,hints=[]}={}) {
 const boxes=source.map(([id,a,b])=>({id,a,b,area:a*b})).sort((a,b)=>b.area-a.area||a.id-b.id);
 if(boxes.some(b=>!Number.isInteger(b.a)||!Number.isInteger(b.b)||b.a<=0||b.b<=0||b.a>side||b.b>side)||
    boxes.reduce((s,b)=>s+b.area,0)!==side*side||new Set(boxes.map(x=>x.id)).size!==boxes.length)throw Error('Wrong dimensions, area or IDs');
 const end=2*side,need=new Int16Array(end+1),available=boxes.map(()=>true);
 need[0]=1;need[side]=-2;need[end]=1;
 // The cubic moment fixes the weighted sum of starts:
 // 2 sum(area*t) = 2 side^3 - sum(area*(w+h)).
 const moment=2*side**3-boxes.reduce((s,r)=>s+r.area*(r.a+r.b),0);
 const put=(r,t,sgn)=>{need[t]-=sgn;need[t+r.a]+=sgn;need[t+r.b]+=sgn;need[t+r.a+r.b]-=sgn;};
 const placed=[],dead=new Set();let nodes=0,rejected=0,momentRejected=0,cacheHits=0,ordinal=0,stopped=false,pass=null,maxDepth=0;
 function choose(count,start,t,left,area,weighted,mask) {
  if(count===0)return sweep(t+1,left,area,weighted,mask);
  let ids=[];for(let i=start;i<boxes.length;i++)if(available[i]&&t+boxes[i].a+boxes[i].b<=end)ids.push(i);
  if(ids.length<count)return false;
  if(hints.length)ids.sort((a,b)=>Number(hints.includes(boxes[b].id+'/'+t))-Number(hints.includes(boxes[a].id+'/'+t)));
  for(const i of ids){
   if(placed.length===0){const k=ordinal++;if(k<first)continue;if(k>=last)break;}
   const b=boxes[i];available[i]=false;placed.push([b.id,t]);put(b,t,1);
   if(choose(count-1,i+1,t,left-1,area-b.area,weighted-2*b.area*t,mask^(1n<<BigInt(i))))return true;
   put(b,t,-1);placed.pop();available[i]=true;if(stopped)return false;
  }return false;
 }
 function sweep(t,left,area,weighted,mask) {
  if(++nodes>nodeLimit){stopped=true;return false;}maxDepth=Math.max(maxDepth,placed.length);
  while(t<=end&&need[t]===0)t++;
  if(t>end){if(left===0){pass=placed.map(p=>p.slice());return true;}return false;}
  if(!left||need[t]<0||need[t]>left){rejected++;return false;}
  if(weighted<2*area*t){momentRejected++;return false;}
  let pos=0;const code=[];for(let j=t;j<=end;j++)if(need[j]){
   if(need[j]>0)pos+=need[j];code.push(j,need[j]+boxes.length+3);}
  if(pos>2*left){rejected++;return false;}
  const key=mask+'/'+String.fromCharCode(...code);if(dead.has(key)){cacheHits++;return false;}
  const ok=choose(need[t],0,t,left,area,weighted,mask);
  if(!ok&&!stopped&&dead.size<150000)dead.add(key);return ok;
 }
 sweep(0,boxes.length,side*side,moment,(1n<<BigInt(boxes.length))-1n);
 return {status:pass?'projection':stopped?'partial':'excluded',nodes,first,last:Number.isFinite(last)?last:null,
  next:ordinal-(stopped||pass?1:0),rejected,momentRejected,cacheHits,maxDepth,projection:pass};
}
export {diagonalEvents};