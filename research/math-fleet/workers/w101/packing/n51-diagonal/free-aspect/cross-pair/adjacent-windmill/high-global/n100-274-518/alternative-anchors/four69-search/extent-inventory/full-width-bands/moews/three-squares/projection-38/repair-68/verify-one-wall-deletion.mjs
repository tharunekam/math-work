import {readFileSync} from 'node:fs';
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
    if(opt.chainMemo){memoKey+='|';for(let v=first;v<=width;v++){const wall=opt.cross.endMask(endsLo[v],endsHi[v]);if(wall)memoKey+=String.fromCharCode(v,wall);}}if(opt.memo.has(memoKey))return false;}
   const e=opt.cross?.endMask(endsLo[x],endsHi[x]);const demand=end[x];end[x]=0;
   const stop=eachGroup(demand,l,r,width-x,(cs,p,q)=>{if(opt.hint&&!opt.hint(x,cs))return false;
    const matched=opt.cross?opt.cross.next(wall,e,cs,x):null;if(opt.cross&&!matched){result.cross=(result.cross??0)+1;return false;}
    for(const c of cs){const j=x+w[c],i=c>>1;end[j]+=h[c];endsLo[j]^=lo[i];endsHi[j]^=hi[i];}
    trail.push([x,cs]);const done=step(first,p,q,matched);trail.pop();for(const c of cs){const j=x+w[c],i=c>>1;end[j]-=h[c];endsLo[j]^=lo[i];endsHi[j]^=hi[i];}return done;});
   end[x]=demand;if(!stop&&opt.memo&&result.projections===priorProjections){if(opt.memo.size>=30000)opt.memo.clear();opt.memo.add(memoKey);}return stop;}
  if(opt.cross&&opt.memo&&!opt.chainMemo)throw Error('history-sensitive memo');const v=opt.cross?opt.cross.begin(root):null;if(!opt.cross||v)step(1,l0,r0,v);return result;
 }
 function meetRoots(left,right,cap=10000,options={}) {
 const T=Math.floor((width-Math.max(...w)-1)/2),C=T+1,D=width-C,shade=new Int16Array(D-C).fill(height),ends=[new Int16Array(width+1),new Int16Array(width+1)],memo=new Set(),middleMemo=new Set(),trace=[];
 const out={T,slab:D-C,nodes:0,middle:0,incompatible:0,overload:0,spectral:0,repeated:0,projections:0,geometryNodes:0,geometryLimited:0,status:'exhausted',answer:null};
 if(T<0)throw Error('opposite walls can share a tile');
 function paint(side,at,cs,sign,history=true){for(const c of cs){const x=side?width-at-w[c]:at;for(let u=Math.max(C,x);u<Math.min(D,x+w[c]);u++)shade[u-C]+=sign*h[c];if(history){if(sign<0)trace.push([x,c]);else trace.pop();}}}
 let l0=0,r0=0;for(const [side,root]of [left,right].entries()){let sum=0;for(const c of root){const j=c>>1;if((l0&lo[j])||(r0&hi[j])){out.incompatible++;return out;}l0|=lo[j];r0|=hi[j];ends[side][w[c]]+=h[c];sum+=h[c];}if(sum!==height)throw Error('bad initial edge');paint(side,0,root,-1);}
 function mark(l,r){return (l>>>0).toString(36)+','+(r>>>0).toString(36)+':';}
 function smallUnused(l,r){const ll=(~l&fullL)>>>0,rr=(~r&fullH)>>>0;return ll?labels[31-Math.clz32((ll&-ll)>>>0)]:rr?labels[32+31-Math.clz32((rr&-rr)>>>0)]:width+1;}
 function middle(l,r){let x=0;while(x<shade.length&&!shade[x])x++;if(x===shade.length){if(options.requireAll&&((l|0)!==(fullL|0)||r!==fullH))return false;out.projections++;const per=new Map();for(const [t,c]of trace){if(!per.has(t))per.set(t,[]);per.get(t).push(c);}const sorted=[...per].sort((a,b)=>a[0]-b[0]);const solved=recoverRect(width,height,labels,sorted,options.geometryCap??80000);out.geometryNodes+=solved.nodes;if(solved.limited)out.geometryLimited++;if(!solved.answer)return false;out.answer=solved.answer;out.status='physical';return true;}
  if(out.nodes>=cap){out.status='limit';return true;}out.nodes++;out.middle++;let y=x;while(y<shade.length&&shade[y]>0)y++;if(y-x<smallUnused(l,r)){out.incompatible++;return false;}
  let poss=1n;for(let i=0;i<n;i++)if(!(l&lo[i])&&!(r&hi[i]))poss|=(poss<<BigInt(labels[i]))|(poss<<BigInt(labels[i]+1));for(let i=x;i<shade.length;i++)if((i===x||shade[i]!==shade[i-1])&&!(poss>>BigInt(shade[i])&1n)){out.spectral++;return false;}
  if(options.requireAll){const unknown=[];for(let i=0;i<n;i++)if(!(l&lo[i])&&!(r&hi[i]))unknown.push(labels[i]);for(const k of unknown){let fit=false;for(const w of[k,k+1]){let run=0;const h=2*k+1-w;for(const z of shade){run=z>=h?run+1:0;if(run>=w){fit=true;break;}}if(fit)break;}if(!fit){out.incompatible++;return false;}}}const key=mark(l,r)+String.fromCharCode(...shade);if(middleMemo.has(key)){out.repeated++;return false;}const before=out.projections;
  const ok=eachGroup(shade[x],l,r,y-x,(cs,nl,nr)=>{for(const c of cs){for(let t=x;t<x+w[c];t++)shade[t]-=h[c];trace.push([C+x,c]);}let z=false;if(shade.some(d=>d<0))out.overload++;else z=middle(nl,nr);for(const c of cs){for(let t=x;t<x+w[c];t++)shade[t]+=h[c];trace.pop();}return z;});
  if(!ok&&before===out.projections){if(middleMemo.size>30000)middleMemo.clear();middleMemo.add(key);}return ok;
 }
 function go(l,r){const x=[];for(let side=0;side<2;side++){let j=1;while(j<=T&&!ends[side][j])j++;x.push(j);}if(options.requireAll){const room=width-x[0]-x[1];for(let i=0;i<n;i++)if(!(l&lo[i])&&!(r&hi[i])&&labels[i]>room){out.incompatible++;return false;}}if(x[0]>T&&x[1]>T)return middle(l,r);
  if(out.nodes>=cap){out.status='limit';return true;}out.nodes++;const small=smallUnused(l,r);let best=Infinity,at=-1,side=-1,requiredL=0,requiredR=0;
  for(let j=0;j<2;j++)for(let t=x[j];t<=T&&t<x[j]+small;t++){const d=ends[j][t];if(!d)continue;if(at<0){side=j;at=t;}if(d>precompute)continue;const g=domain(d,l,r,width-t);if(!g.rows.length||(requiredL&g.L)||(requiredR&g.H)){out.incompatible++;return false;}requiredL|=g.L;requiredR|=g.H;if(g.rows.length<best){at=t;side=j;best=g.rows.length;}}
  const key=mark(l,r)+ends.map((a,i)=>{let s='';for(let t=x[i];t<=T;t++)if(a[t])s+=String.fromCharCode(t,a[t]);return s;}).concat(String.fromCharCode(...shade)).join(String.fromCharCode(1000));if(memo.has(key)){out.repeated++;return false;}
  const d=ends[side][at],before=out.projections;ends[side][at]=0;
  const ok=eachGroup(d,l,r,width-at,(cs,p,q)=>{if(options.guide&&!options.guide(side,at,cs))return false;for(const c of cs)ends[side][at+w[c]]+=h[c];paint(side,at,cs,-1);let z=false;if(shade.some(v=>v<0))out.overload++;else z=go(p,q);paint(side,at,cs,1);for(const c of cs)ends[side][at+w[c]]-=h[c];return z;});
  ends[side][at]=d;if(!ok&&before===out.projections){if(memo.size>40000)memo.clear();memo.add(key);}return ok;
 }
 if(!shade.some(v=>v<0))go(l0,r0);return out;
}
 return {meetRoots,run,patterns:groups.reduce((s,row)=>s+row.length,0)};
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



function alteredWalls(side,labels,old,drop=1){const before=new Set(old),added=labels.filter(k=>!before.has(k)),out=[];
 function fill(list,sum,idx){if(sum>side)return;if(sum+list.length>=side)out.push([...list].sort((a,b)=>a-b));for(let j=idx;j<added.length&&sum+added[j]<=side;j++)fill([...list,added[j]],sum+added[j],j+1);}
 function keep(i,lost,current){if(i===old.length){if(lost===drop)fill(current,current.reduce((s,k)=>s+k,0),0);return;}keep(i+1,lost,[...current,old[i]]);if(lost<drop)keep(i+1,lost+1,current);}
 keep(0,0,[]);return out;}
function flexibleWallChain(labels,leftLabels,rightLabels,bottom) {
 const membership=new Int8Array(labels.length),expected=new Int16Array(labels.length).fill(-1);function assign(cs,bit){for(const c of cs){const i=c>>1;if(membership[i])throw Error("opposed edges share a tile");membership[i]=bit;expected[i]=c^1;}}
 assign(leftLabels.map(k=>2*labels.indexOf(k)),1);assign(rightLabels.map(k=>2*labels.indexOf(k)),2);const lo=[0,0],hi=[0,0];for(let i=0;i<labels.length;i++)if(membership[i]){const a=membership[i]===1?0:1;if(i<32)lo[a]|=1<<i;else hi[a]|=1<<(i-32);}
 function endMask(l,h){return Number(!!((l&lo[0])||(h&hi[0]))) | (2*Number(!!((l&lo[1])||(h&hi[1]))));}
 function cover(cs,ends){let occurred=0;for(const c of cs){const i=c>>1,wall=membership[i];if(!wall)continue;if(occurred&wall)return 0;occurred|=wall;}return occurred===ends?1:0;}
 const root=bottom.map(c=>c^1);return{root,cross:{begin:q=>cover(q,3),endMask,next:(_,ends,cs)=>cover(cs,ends)}};}
function wallOrientations(side,labels,inventories){return inventories.map((ks,wall)=>{const all=[];function go(i,sum,a){if(i===ks.length){if(sum===side)all.push(a);return;}const k=ks[i],j=labels.indexOf(k);for(let r=0;r<=1;r++)go(i+1,sum+(wall===2?k+r:k+1-r),[...a,2*j+r]);}go(0,0,[]);return all;});}
function flexibleWallScan(side,labels,faces,engine,recover,cap,selected=null){
 const bottom=faces[2],oriented=[];function make(i,sum,cs){if(i===bottom.length){if(sum===side)oriented.push(cs);return;}const k=bottom[i],j=labels.indexOf(k);for(let e=0;e<2;e++)make(i+1,sum+k+e,[...cs,2*j+e]);}make(0,0,[]);
 const out={oriented:oriented.length,tested:0,exhausted:0,nodes:0,projections:0,geometryNodes:0,limits:[],answer:null};for(const [i,b]of oriented.entries()){if(selected&&!selected.has(i))continue;
 const e=flexibleWallChain(labels,faces[0],faces[1],b),accepted=physical=>physical.map(([k,y,x,h,w])=>[k,x,y,w,h]);let limited=false;const r=engine.run(e.root,cap,{cross:e.cross,chainMemo:true,memo:new Set(),accept(q){const g=recover(side,side,labels,q,250000);out.geometryNodes+=g.nodes;limited||=g.limited;if(g.answer){out.answer=accepted(g.answer);return true;}return false;}});
 out.tested++;out.nodes+=r.nodes;out.projections+=r.projections;if(r.status==='exhausted'&&!limited)out.exhausted++;else out.limits.push(i);if(out.answer)break;}return out;}
const record=JSON.parse(readFileSync(new URL("one-wall-deletion.json",import.meta.url)));
const {labels,summary}=record,faces=summary.faceLabels;
const options=faces.map(f=>[alteredWalls(376,labels,f,0),alteredWalls(376,labels,f,1)]);
const overlap=(a,b)=>a.filter(k=>b.includes(k)).length;
const engine=projectionEngine(376,376,labels,103);let at=0,nodes=0,roots=0;
for(const drops of [[0,0,0],[1,0,0],[0,1,0],[0,0,1]])
for(const l of options[0][drops[0]])for(const r of options[1][drops[1]])if(!overlap(l,r))
for(const b of options[2][drops[2]])if(overlap(l,b)===1&&overlap(r,b)===1){
  const f=[l,r,b],run=flexibleWallScan(376,labels,f,engine,recoverRect,200000);
  const row=[...f,run.tested,run.nodes];
  if(run.exhausted!==run.tested||run.projections||run.answer||JSON.stringify(row)!==JSON.stringify(record.rows[at]))throw Error("case "+at);
  nodes+=run.nodes;roots+=run.tested;at++;
}
if(at!==summary.cases||roots!==summary.roots||nodes!==summary.states)throw Error("summary");
console.log({at,roots,nodes});