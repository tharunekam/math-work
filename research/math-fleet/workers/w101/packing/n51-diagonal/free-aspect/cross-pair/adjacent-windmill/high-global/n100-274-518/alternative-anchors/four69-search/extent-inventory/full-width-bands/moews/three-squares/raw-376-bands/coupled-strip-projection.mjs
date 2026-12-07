function projectionEngine(width, height, labels, precompute=150) {
 if(labels.length>52||labels.some((k,i)=>k<=0||(i&&k<=labels[i-1])))throw Error("positive increasing labels required");
 const n=labels.length,hi=labels.map((_,i)=>i<32?0:1<<(i-32)),lo=labels.map((_,i)=>i<32?1<<i:0);
 const w=labels.flatMap(k=>[k,k+1]),h=labels.flatMap(k=>[k+1,k]),fullL=n>=32?-1:2**n-1,fullH=n>32?2**(n-32)-1:0;
 const groups=Array.from({length:precompute+1},()=>[]),items=[];
 function index(i,sum,l,r,maxWidth){if(sum)groups[sum].push([l,r,maxWidth,items.slice()]);
  for(let j=i;j<n&&sum+labels[j]<=precompute;j++)for(const c of [2*j,2*j+1]){if(sum+h[c]>precompute)continue;items.push(c);index(j+1,sum+h[c],l|lo[j],r|hi[j],Math.max(maxWidth,w[c]));items.pop();}}
 index(0,0,0,0,0);
 const maxDim=labels.at(-1)+1,domainCache=new Map();
 function domain(d,l,r,room){room=Math.min(room,maxDim);const key=(l>>>0).toString(36)+','+(r>>>0).toString(36)+','+d+','+room;const old=domainCache.get(key);if(old)return old;
  let L=-1,H=-1;const rows=[];for(const a of groups[d])if(!(l&a[0])&&!(r&a[1])&&a[2]<=room){rows.push(a);L&=a[0];H&=a[1];}
  const ans={rows,L,H};if(domainCache.size>=30000)domainCache.clear();domainCache.set(key,ans);return ans;}
 function eachGroup(d,l,r,room,visit) {
  if(d<=precompute){for(const [a,b,len,cs]of domain(d,l,r,room).rows)if(visit(cs,l|a,r|b))return true;return false;}
  const keep=(1n<<BigInt(d+1))-1n,opt=[],suffix=[1n];
  for(let j=n-1;j>=0;j--){if((l&lo[j])||(r&hi[j]))continue;const opts=[2*j,2*j+1].filter(c=>w[c]<=room&&h[c]<=d);if(!opts.length)continue;
   opt.push(opts);const prev=suffix.at(-1);let mask=prev;for(const c of opts)mask|=prev<<BigInt(h[c]);suffix.push(mask&keep);}
  const list=[];function sub(i,left,a,b){if(!left)return visit(list,a,b);if(!i||!(suffix[i]>>BigInt(left)&1n))return false;
   for(const c of opt[i-1])if(h[c]<=left){list.push(c);const stop=sub(i-1,left-h[c],a|lo[c>>1],b|hi[c>>1]);list.pop();if(stop)return true;}return sub(i-1,left,a,b);}
  return sub(opt.length,d,l,r);
 }
 const lateLo=new Int32Array(width+1),lateHi=new Int32Array(width+1);
 for(let x=0;x<=width;x++)for(let i=0;i<n;i++)if(x+labels[i]>width){lateLo[x]|=lo[i];lateHi[x]|=hi[i];}
 function run(root, cap, opt={}) {
  const endsLo=new Int32Array(width+1),endsHi=new Int32Array(width+1),end=new Int16Array(width+1),trail=[[0,root.slice()]],result={status:"exhausted",nodes:0,window:0,shared:0,late:0,projections:0,answer:null};
  let l0=0,r0=0,z=0;for(const c of root){const i=c>>1;if(c<0||c>=2*n||w[c]>width||(lo[i]&l0)||(hi[i]&r0))throw Error("bad root");l0|=lo[i];r0|=hi[i];end[w[c]]+=h[c];endsLo[w[c]]|=lo[i];endsHi[w[c]]|=hi[i];z+=h[c];}
  if(!opt.prefix&&z!==height)throw Error("initial boundary height");
  function step(from,l,r,wall){let first=from;while(first<width&&!end[first])first++;
   if(opt.prefix&&first>opt.horizon){if(opt.canFinish&&!opt.canFinish(l,r))return false;result.status="projection";return true;}
   if(first===width){if(end[width]!==height||(!opt.optional&&((l|0)!==(fullL|0)||r!==fullH)))return false;
    result.projections++;const answer=trail.map(([x,c])=>[x,c.slice()]).sort((a,b)=>a[0]-b[0]);
    if(opt.accept&&!opt.accept(answer))return false;result.status="projection";result.answer=answer;return true;}
   if(opt.deadlines&&opt.deadlines.some(([x,i])=>x<first&&!((lo[i]&l)||(hi[i]&r)))){result.late++;return false;}
   if(!opt.optional&&((lateLo[first]&~l)||(lateHi[first]&~r))){result.late++;return false;}
   if(result.nodes>=cap){result.status="limit";return true;}result.nodes++;
   let x=first,best=Infinity,essentialLo=0,essentialHi=0;const a=(~l&fullL)>>>0,b=(~r&fullH)>>>0;
   const short=a?labels[31-Math.clz32((a&-a)>>>0)]:(b?labels[32+31-Math.clz32((b&-b)>>>0)]:width+1);
   const window=opt.earliest?first+1:Math.min(width,first+short,opt.prefix?opt.horizon+1:width);
   for(let t=first;t<window;t++){const demand=end[t];if(!demand||demand>precompute)continue;const possible=domain(demand,l,r,width-t),count=possible.rows.length,u=possible.L,v=possible.H;
    if(!count){result.window++;return false;}if((u&essentialLo)||(v&essentialHi)){result.shared++;return false;}
    essentialLo|=u;essentialHi|=v;if(count<best){best=count;x=t;}}
   let memoKey;const priorProjections=result.projections;
   if(opt.memo){memoKey=(l>>>0).toString(36)+','+(r>>>0).toString(36)+':';for(let u=first;u<=width;u++)if(end[u])memoKey+=String.fromCharCode(u,end[u]);
    if(opt.memo.has(memoKey))return false;}
   const e=opt.cross?.endMask(endsLo[x],endsHi[x]);const demand=end[x];end[x]=0;
   const stop=eachGroup(demand,l,r,width-x,(cs,p,q)=>{if(opt.hint&&!opt.hint(x,cs))return false;
    const matched=opt.cross?opt.cross.next(wall,e,cs,x):null;if(opt.cross&&!matched){result.cross=(result.cross??0)+1;return false;}
    for(const c of cs){const j=x+w[c],i=c>>1;end[j]+=h[c];endsLo[j]^=lo[i];endsHi[j]^=hi[i];}
    trail.push([x,cs]);const done=step(first,p,q,matched);trail.pop();for(const c of cs){const j=x+w[c],i=c>>1;end[j]-=h[c];endsLo[j]^=lo[i];endsHi[j]^=hi[i];}return done;});
   end[x]=demand;if(!stop&&opt.memo&&result.projections===priorProjections){if(opt.memo.size>=30000)opt.memo.clear();opt.memo.add(memoKey);}return stop;}
  if(opt.cross&&opt.memo)throw Error('history-sensitive memo');const v=opt.cross?opt.cross.begin(root):null;if(!opt.cross||v)step(1,l0,r0,v);return result;
 }
 function coupledRoots(left,right,cap=10000,guide=null) {
 const horizon=Math.floor((width-Math.max(...w)-1)/2),ends=[new Int16Array(width+1),new Int16Array(width+1)],memo=new Set(),out={horizon,nodes:0,incompatible:0,repeated:0,status:'exhausted'};
 if(horizon<0)throw Error('opposite edges may share a tile');let l=0,r=0;
 for(const [s,root] of [left,right].entries()){let hh=0;for(const c of root){const j=c>>1;if((l&lo[j])||(r&hi[j])){out.incompatible++;return out;}l|=lo[j];r|=hi[j];ends[s][w[c]]+=h[c];hh+=h[c];}if(hh!==height)throw Error('wrong edge');}
 function go(l,r){const x=[];for(let side=0;side<2;side++){let j=1;while(j<=horizon&&!ends[side][j])j++;x.push(j);}if(x[0]>horizon&&x[1]>horizon){out.status='partial projection';return true;}
  if(out.nodes>=cap){out.status='limit';return true;}out.nodes++;
  const ll=(~l&fullL)>>>0,rr=(~r&fullH)>>>0,small=ll?labels[31-Math.clz32((ll&-ll)>>>0)]:rr?labels[32+31-Math.clz32((rr&-rr)>>>0)]:width+1;
  let best=Infinity,at=-1,side=-1,requiredL=0,requiredR=0;
  for(let j=0;j<2;j++)for(let pos=x[j];pos<=horizon&&pos<x[j]+small;pos++){const d=ends[j][pos];if(!d)continue;if(at<0){side=j;at=pos;}if(d>precompute)continue;
   const g=domain(d,l,r,width-pos);if(!g.rows.length||(requiredL&g.L)||(requiredR&g.H)){out.incompatible++;return false;}
   requiredL|=g.L;requiredR|=g.H;if(g.rows.length<best){at=pos;side=j;best=g.rows.length;}}
  const tag=(l>>>0).toString(36)+','+(r>>>0).toString(36)+':'+ends.map((z,i)=>{let t='';for(let k=x[i];k<=horizon;k++)if(z[k])t+=String.fromCharCode(k,z[k]);return t;}).join(String.fromCharCode(1000));
  if(memo.has(tag)){out.repeated++;return false;}const d=ends[side][at];ends[side][at]=0;const ok=eachGroup(d,l,r,width-at,(cs,p,q)=>{if(guide&&!guide(side,at,cs))return false;
   for(const c of cs)ends[side][at+w[c]]+=h[c];const z=go(p,q);for(const c of cs)ends[side][at+w[c]]-=h[c];return z;});ends[side][at]=d;if(!ok){if(memo.size>40000)memo.clear();memo.add(tag);}return ok;
 }
 go(l,r);return out;
}
 return {coupledRoots,run,patterns:groups.reduce((s,row)=>s+row.length,0)};
}

function boundaryRoots(width,height,labels,visit,low=0,codes=[0]) {
 const n=labels.length,dp=Array(n+1);dp[n]=Array(height+1).fill(0);dp[n][0]=1;
 for(let i=n-1;i>=low;i--){const p=dp[i+1],r=p.slice(),k=labels[i];for(let d=k;d<=height;d++){if(k<=width&&d>k)r[d]+=p[d-k-1];if(k+1<=width)r[d]+=p[d-k];}dp[i]=r;}
 const path=[];let count=0;for(let key of codes){let need=height;path.length=0;for(let i=0;i<low;i++){const c=key%3;key=Math.floor(key/3);if(c){need-=labels[i]+(c===1?1:0);path.push(2*i+c-1);}}
  function descend(i,d){if(d===0){visit(path);count++;return;}if(d<0||i>=n||!dp[i][d])return;
   descend(i+1,d);const k=labels[i];if(k<=width&&k+1<=d){path.push(2*i);descend(i+1,d-k-1);path.pop();}if(k+1<=width&&k<=d){path.push(2*i+1);descend(i+1,d-k);path.pop();}}
  if(need>=0)descend(low,need);}
 return count;
}


function recoverRect(W,H,L,trace,limit=2000000) {
 const records=trace.flatMap(([x,cs])=>cs.map(c=>({k:L[c>>1],x,w:L[c>>1]+(c%2),h:L[c>>1]+1-(c%2)})));
 if(records.reduce((s,r)=>s+r.w*r.h,0)!==W*H)throw Error("area");
 const xs=[...new Set([0,W,...records.flatMap(r=>[r.x,r.x+r.w])])].sort((a,b)=>a-b),index=new Map(xs.map((x,i)=>[x,i])),occupied=Array(xs.length-1).fill(0n),done=(1n<<BigInt(H))-1n,origin=records.map(()=>-1),at=xs.map(x=>records.map((r,i)=>r.x===x?i:-1).filter(i=>i>=0));
 let nodes=0,limited=false,answer=null;function visit(j){if(answer||limited)return;if(nodes++>=limit){limited=true;return;}while(j<occupied.length&&occupied[j]===done)j++;
  if(j===occupied.length){answer=records.map((r,i)=>[r.k,r.x,origin[i],r.w,r.h]);return;}
  const free=done^occupied[j],y=(free&-free).toString(2).length-1;
  for(const i of at[j]){const r=records[i];if(origin[i]>=0||y+r.h>H)continue;const m=((1n<<BigInt(r.h))-1n)<<BigInt(y),end=index.get(r.x+r.w);
   let valid=true;for(let k=j;k<end;k++)if(m&occupied[k]){valid=false;break;}if(!valid)continue;origin[i]=y;for(let k=j;k<end;k++)occupied[k]|=m;
   visit(j);for(let k=j;k<end;k++)occupied[k]^=m;origin[i]=-1;if(answer||limited)return;}}
 visit(0);return{nodes,limited,answer};
}


function stripGate(W,H,L) {
 const pool=L.filter(k=>k<=H&&k<=W),required=W*H,t=BigInt(required),mask=(1n<<(t+1n))-1n;let area=1n,width=1n;
 for(const k of pool){area=(area|area<<BigInt(k*(k+1)))&mask;let d=width;if(k<=H&&k+1<=W)d|=width<<BigInt(k+1);if(k+1<=H&&k<=W)d|=width<<BigInt(k);width=d;}
 return {eligible:!!((area>>t&1n)&&(width>>BigInt(W)&1n)),pool};}
function scanHeight(W,H,L,options={}) {
 const z={width:W,height:H,rawRoots:0,clipped:0,nodes:0,projections:0,geometry:0,limitedGeometry:0,physical:[],limitedRoots:[]};
 const g=stripGate(W,H,L);if(!g.eligible)return z;
 const labels=g.pool,eng=projectionEngine(W,H,labels,Math.min(103,H)),cap=options.cap??600,ordinal=options.ordinal??0,end=options.end??Infinity;
 const prec=[0n,0n];let idx=0;
 function visit(start){const id=idx++;if(id<ordinal||id>=end)return;const r=eng.run(start,cap,{optional:true,accept:q=>{z.projections++;const p=recoverRect(W,H,labels,q,options.geometryCap??35000);z.geometry+=p.nodes;if(p.limited)z.limitedGeometry++;if(p.answer){z.physical.push({id,tiles:p.answer,profile:q});return true;}return false;}});z.nodes+=r.nodes;if(r.status==='limit')z.limitedRoots.push(id);}
 z.rawRoots=boundaryRoots(W,H,labels,visit);return z;
}
function refineOpposite(W,H,L,pairs,cap) {const needed=new Set(pairs.flat()),q=L.filter(k=>k<=H&&k<=W),bank=new Map();let i=0;boundaryRoots(W,H,q,u=>{if(needed.has(i))bank.set(i,u.slice());i++;});
 const e=projectionEngine(W,H,q,Math.min(110,H)),out={height:H,input:pairs.length,removed:0,area:0,dead:0,nodes:0,open:[],capped:[]};
 for(const [a,b]of pairs){const aa=bank.get(a),bb=bank.get(b);const must=new Set([...aa,...bb].map(c=>c>>1));let d=W*H;for(const j of must)d-=q[j]*(q[j]+1);if(d<0){out.area++;out.removed++;continue;}let possible=1n,keep=(1n<<BigInt(d+1))-1n;for(let j=0;j<q.length;j++)if(!must.has(j))possible=(possible|possible<<BigInt(q[j]*(q[j]+1)))&keep;
 if(!(possible>>BigInt(d)&1n)){out.area++;out.removed++;continue;}const v=e.coupledRoots(aa,bb,cap);out.nodes+=v.nodes;if(v.status==='exhausted'){out.dead++;out.removed++;}else if(v.status==='limit')out.capped.push([a,b]);else out.open.push([a,b]);}return out;}
export {refineOpposite,projectionEngine};
