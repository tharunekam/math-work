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
   let x=first,best=Infinity,essentialLo=0,essentialHi=0,selected=null;const a=(~l&fullL)>>>0,b=(~r&fullH)>>>0;
   const short=a?labels[31-Math.clz32((a&-a)>>>0)]:(b?labels[32+31-Math.clz32((b&-b)>>>0)]:width+1);
   const window=opt.earliest?first+1:Math.min(width,first+short,opt.prefix?opt.horizon+1:width);
   for(let t=first;t<window;t++){const demand=end[t];if(!demand||demand>precompute)continue;const possible=domain(demand,l,r,width-t);let count=possible.rows.length,u=possible.L,v=possible.H,choices;
    if(opt.cross&&opt.crossAware&&count){const e=opt.cross.endMask(endsLo[t],endsHi[t]);choices=[];u=-1;v=-1;
      for(const candidate of possible.rows){const [a,b,len,cs]=candidate,neighbor=opt.cross.next(wall,e,cs,t);if(!neighbor){result.cross=(result.cross??0)+1;continue;}u&=a;v&=b;choices.push([a,b,cs,neighbor]);}count=choices.length;}
    if(!count){result.window++;return false;}if((u&essentialLo)||(v&essentialHi)){result.shared++;return false;}
    essentialLo|=u;essentialHi|=v;if(count<best){best=count;x=t;selected=choices;}}
   let memoKey;const priorProjections=result.projections;
   if(opt.memo){memoKey=(l>>>0).toString(36)+','+(r>>>0).toString(36)+':';for(let u=first;u<=width;u++)if(end[u])memoKey+=String.fromCharCode(u,end[u]);
    if(opt.memo.has(memoKey))return false;}
   const e=opt.cross?.endMask(endsLo[x],endsHi[x]);const demand=end[x];end[x]=0;
   const visit=(cs,p,q,already)=>{if(opt.hint&&!opt.hint(x,cs))return false;
    const matched=already||(opt.cross?opt.cross.next(wall,e,cs,x):null);if(opt.cross&&!matched){result.cross=(result.cross??0)+1;return false;}
    for(const c of cs){const j=x+w[c],i=c>>1;end[j]+=h[c];endsLo[j]^=lo[i];endsHi[j]^=hi[i];}
    trail.push([x,cs]);const done=step(first,p,q,matched);trail.pop();for(const c of cs){const j=x+w[c],i=c>>1;end[j]-=h[c];endsLo[j]^=lo[i];endsHi[j]^=hi[i];}return done;};
   const stop=selected?selected.some(([a,b,cs,w])=>visit(cs,l|a,r|b,w)):eachGroup(demand,l,r,width-x,visit);
   end[x]=demand;if(!stop&&opt.memo&&result.projections===priorProjections){if(opt.memo.size>=30000)opt.memo.clear();opt.memo.add(memoKey);}return stop;}
  if(opt.cross&&opt.memo)throw Error('history-sensitive memo');const v=opt.cross?opt.cross.begin(root):null;if(!opt.cross||v)step(1,l0,r0,v);return result;
 }
 return {run,patterns:groups.reduce((s,row)=>s+row.length,0)};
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

function realizeProjection(S,L,trace,limit=2000000) {
 const records=trace.flatMap(([x,cs])=>cs.map(c=>({k:L[c>>1],x,w:L[c>>1]+(c%2),h:L[c>>1]+1-(c%2)})));
 if(records.reduce((s,r)=>s+r.w*r.h,0)!==S*S)throw Error("area");
 const xs=[...new Set([0,S,...records.flatMap(r=>[r.x,r.x+r.w])])].sort((a,b)=>a-b),index=new Map(xs.map((x,i)=>[x,i])),occupied=Array(xs.length-1).fill(0n),done=(1n<<BigInt(S))-1n,origin=records.map(()=>-1),at=xs.map(x=>records.map((r,i)=>r.x===x?i:-1).filter(i=>i>=0));
 let nodes=0,limited=false,answer=null;function visit(j){if(answer||limited)return;if(nodes++>=limit){limited=true;return;}while(j<occupied.length&&occupied[j]===done)j++;
  if(j===occupied.length){answer=records.map((r,i)=>[r.k,r.x,origin[i],r.w,r.h]);return;}
  const free=done^occupied[j],y=(free&-free).toString(2).length-1;
  for(const i of at[j]){const r=records[i];if(origin[i]>=0||y+r.h>S)continue;const m=((1n<<BigInt(r.h))-1n)<<BigInt(y),end=index.get(r.x+r.w);
   let valid=true;for(let k=j;k<end;k++)if(m&occupied[k]){valid=false;break;}if(!valid)continue;origin[i]=y;for(let k=j;k<end;k++)occupied[k]|=m;
   visit(j);for(let k=j;k<end;k++)occupied[k]^=m;origin[i]=-1;if(answer||limited)return;}}
 visit(0);return{nodes,limited,answer};
}

function screenPrefix(width,height,labels,K,previousK,parents,engine,cap=7000) {
 const n=labels.length,high=labels.slice(K),horizon=labels[K]-1,paths=[],powers=labels.map((_,i)=>3**i);
 const result={K,previousK,horizon,checked:0,open:0,exhausted:0,limited:0,states:0,totalCompletable:0,keptCompletions:0,paths};
 const counts=Array(height+1).fill(0);counts[0]=1;for(const k of high)for(let j=height;j>=k;j--)counts[j]+=(j>k?counts[j-k-1]:0)+counts[j-k];
 const masks=Array(n-K),bits=Array(height+1).fill(0n).map((_,i)=>1n<<BigInt(i)),memo=new Map(),keep=(1n<<BigInt(height+1))-1n;
 for(let i=K;i<n;i++)masks[i-K]=i<32?[1<<i,0]:[0,1<<(i-32)];
 function tail(l,r,amount){let key=0;for(let i=0;i<masks.length;i++)if((masks[i][0]&l)||(masks[i][1]&r))key+=2**i;
  let area=memo.get(key);if(area===undefined){area=1n;for(let i=0;i<high.length;i++)if(!(Math.floor(key/2**i)%2)){const k=high[i];area=(area|area<<BigInt(k)|area<<BigInt(k+1))&keep;}if(memo.size>=30000)memo.clear();memo.set(key,area);}return Boolean(area&bits[amount]);}
 const top=[];function visit(i,used,code){if(used>height)return;if(i===K){const need=height-used;if(!counts[need])return;result.checked++;result.totalCompletable+=counts[need];
  const a=engine.run(top,cap,{prefix:true,optional:true,horizon,canFinish:(l,r)=>tail(l,r,need)});result.states+=a.nodes;
  if(a.status==="exhausted"){result.exhausted++;return;}if(a.status==="limit")result.limited++;result.open++;result.keptCompletions+=counts[need];paths.push(code);return;}
  visit(i+1,used,code);for(const o of [0,1]){const k=labels[i];if(k+o>width||used+k+1-o>height)continue;top.push(2*i+o);visit(i+1,used+k+1-o,code+(o+1)*powers[i]);top.pop();}}
 for(const original of parents){let code=original,s=0;top.length=0;for(let i=0;i<previousK;i++){const o=code%3;code=Math.floor(code/3);if(o){top.push(2*i+o-1);s+=labels[i]+2-o;}}visit(previousK,s,original);}return result;
}

function independentStripProjection(labels,bound) {
 const by=Array.from({length:bound+1},()=>[]),path=[];
 function subsets(start,amount,inUse,longest){if(path.length)by[amount].push({mask:inUse,parts:path.slice(),longest});
  for(let i=start;i<labels.length;i++){const k=labels[i];if(amount+k>bound)break;
   for(const [run,weight]of [[k+1,k],[k,k+1]]){if(amount+weight>bound||run>bound)continue;path.push([run,weight]);subsets(i+1,amount+weight,inUse|(1n<<BigInt(i)),Math.max(longest,run));path.pop();}}}
 subsets(0,0,0n,0);
 function solve(side,limit=Infinity){let states=0,roots=0,solutions=0,truncated=false;
  const debt=new Int16Array(side+1);
  function traverse(at,remaining){if(truncated)return;while(at<side&&debt[at]===0)at++;
   if(at===side){if(debt[side]!==side)throw Error("unbalanced terminal lifetime");solutions++;return;}
   if(states++>=limit){truncated=true;return;}const due=debt[at];debt[at]=0;
   for(const step of by[due]){if(step.longest>side-at||(remaining&step.mask))continue;
    for(const [d,q]of step.parts)debt[at+d]+=q;traverse(at+1,remaining|step.mask);for(const[d,q]of step.parts)debt[at+d]-=q;
    if(truncated)break;}debt[at]=due;
  }
  for(const start of by[side]){if(start.longest>side)continue;roots++;for(const[d,q]of start.parts)debt[d]+=q;traverse(1,start.mask);for(const[d,q]of start.parts)debt[d]-=q;if(truncated)break;}
  return {side,states,roots,solutions,truncated};
 }
 return{solve,groups:by.map(r=>r.length)};
}



export {projectionEngine,realizeProjection};
