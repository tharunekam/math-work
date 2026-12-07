import fs from 'node:fs';
const enumerateThree=(S,raw,panels)=>{
const bas=raw[0],full=(1<<raw.length)-1,sz=Array.from({length:S+1},()=>Array(S+1).fill(null)),M=new Map(),result={splits:0,dimmed:0,orientedTriples:0,reduced:0};
for(const [u,v,h] of panels){let m=Number(BigInt('0x'+h)>>BigInt(bas-1));if(u>S||v>S)continue;for(const [w,t] of u===v?[[u,v]]:[[u,v],[v,u]]){if(!sz[w][t])sz[w][t]=[];sz[w][t].push(m);}}
const configs=[[0,1,2,3,4],[0,2,1,3,4],[0,4,1,2,3]];function slot(x,y,w,h){return [x,y,w,h,sz[w][h]];}
for(let x1=1;x1<S-1;x1++)for(let x2=x1+1;x2<S;x2++)for(let y1=1;y1<S-1;y1++)for(let y2=y1+1;y2<S;y2++){
const p=[slot(0,y2,x2,S-y2),slot(x2,y1,S-x2,S-y1),slot(x1,0,S-x1,y1),slot(0,0,x1,y2),slot(x1,y1,x2-x1,y2-y1)];result.splits++;
for(let [a,b,i,j,k]of configs){const A=p[i][4],B=p[j][4],C=p[k][4];if(!A||!B||!C)continue;result.dimmed++;
for(const m of A)for(const n of B)if(!(m&n))for(const t of C)if(!((m|n)&t)){result.orientedTriples++;const rem=full^(m|n|t),sa=p[a].slice(2,4).sort((x,y)=>x-y),sb=p[b].slice(2,4).sort((x,y)=>x-y);let key=[...([sa,sb].sort((u,v)=>u[0]-v[0]||u[1]-v[1])).flat(),rem].join(',');if(!M.has(key)){M.set(key,{rem,blanks:[p[a].slice(0,4),p[b].slice(0,4)],fixed:[[...p[i].slice(0,4),m],[...p[j].slice(0,4),n],[...p[k].slice(0,4),t]]});}}}}
result.reduced=M.size;return {result,jobs:[...M.values()]};
};
const solveTwo=(side,raw,jobs,run,limit=100000)=>{
 const cache=new Map(),stats={cases:jobs.length,subsetPartitions:0,fitRejected:0,completeRectangularSearches:0,partialRectangularSearches:0,witnessRectangles:0,firstSurvivors:0,recoveries:0,nodes:0},pending=[],positive=[],rectangles=[];
 function pop(m){let n=0;for(;m;m&=m-1)n++;return n;}function labels(mask){return raw.filter((_,i)=>mask>>i&1);}
 function fits(m,W,H){for(let k of labels(m))if(k>Math.min(W,H)||k+1>Math.max(W,H))return false;return true;}
 function lookup(w,h,m){const W=Math.min(w,h),H=Math.max(w,h),key=[W,H,m].join(',');let q=cache.get(key);if(q)return q;
  const ids=labels(m);q=run(W,H,ids.map(k=>[k,k+1]),limit);q={W,H,m,complete:!q.capped,nodes:q.nodes,interrupted:q.interrupted,witness:q.witness?.map(([i,...v])=>[ids[i],...v])??null};stats.nodes+=q.nodes;stats[q.complete?'completeRectangularSearches':'partialRectangularSearches']++;if(q.witness){stats.witnessRectangles++;rectangles.push(q);}else if(!q.complete)pending.push(q);cache.set(key,q);return q;}
 function orient(c,box){return c.witness.map(([k,x,y,w,h])=>c.W===box[2]?[k,box[0]+x,box[1]+y,w,h]:[k,box[0]+y,box[1]+x,h,w]);}
 for(let j=0;j<jobs.length;j++){const job=jobs[j],A=job.blanks[0],B=job.blanks[1];const indices=raw.map((_,i)=>i).filter(i=>job.rem>>i&1),split=Math.floor(indices.length/2),target=A[2]*A[3];
  function sums(xs){let group=[[0,0]];for(const i of xs){let g=group.length,k=raw[i],a=k*(k+1);for(let j=0;j<g;j++)if(group[j][0]+a<=target)group.push([group[j][0]+a,group[j][1]|1<<i]);}return group;}
  const right=new Map();for(const [v,m] of sums(indices.slice(split))){let a=right.get(v);if(!a)right.set(v,a=[]);a.push(m);}
  for(const [u,left] of sums(indices.slice(0,split)))for(const r of right.get(target-u)||[]){const a=left|r,b=job.rem^a;stats.subsetPartitions++;if(!fits(a,A[2],A[3])||!fits(b,B[2],B[3])){stats.fitRejected++;continue;}
   let pair=[[A,a],[B,b]];pair.sort((a,b)=>pop(a[1])-pop(b[1]));const[[e,x],[f,y]]=pair;const q=lookup(e[2],e[3],x);if(!q.witness&&q.complete)continue;stats.firstSurvivors++;
   const p=lookup(f[2],f[3],y);if(!p.witness&&p.complete)continue;if(q.witness&&p.witness){stats.recoveries++;positive.push({j,job,raw:[...orient(q,e),...orient(p,f)]});return {stats,pending,rectangles,positive};}positive.push({j,censored:true,keys:[q,p].map(e=>[e.W,e.H,e.m]),job});}}
 return {stats,pending,rectangles,positive};};
const enumerateFour=(side,raw,panels,entryLimit=1000000)=>{
 const base=raw[0],full=(1<<raw.length)-1,memo=new Map(),seen=new Map();const stats={splits:0,completeFrames:0,orientedAssignments:0,distinctResiduals:0,tooLarge:0,auditLimit:false};
 for(const [a,b,h] of panels){const m=Number(BigInt("0x"+h)>>BigInt(base-1));if(m&~full)throw Error('raw support');for(const [w,t] of (a===b?[[a,b]]:[[a,b],[b,a]])){let key=w*512+t;let list=memo.get(key);if(!list)memo.set(key,list=[]);list.push(m);}}
 function slot(x,y,w,h){return {x,y,w,h,opts:memo.get(w*512+h)};}
 function subcase(slots,unknown){const others=slots.map((v,i)=>[v,i]).filter(([,i])=>i!==unknown).sort(([a],[b])=>a.opts.length-b.opts.length);const picked=[];const missing=slots[unknown];
 function add(i,union){if(i<4){const [sq,j]=others[i];for(const m of sq.opts)if(!(m&union)){picked[i]=[j,m];add(i+1,m|union);}return;}
  stats.orientedAssignments++;const mask=full^union;if(!mask)throw Error('empty residual');const L=Math.min(missing.w,missing.h),H=Math.max(missing.w,missing.h);
  for(let v=mask;v;v&=v-1){const k=base+31-Math.clz32(v&-v);if(k>L||k+1>H){stats.tooLarge++;return;}}
  const key=[L,H,mask].join(',');if(!seen.has(key)){seen.set(key,{w:missing.w,h:missing.h,m:mask,missing:[missing.x,missing.y,missing.w,missing.h],panels:picked.map(([j,m])=>[slots[j].x,slots[j].y,slots[j].w,slots[j].h,m]),unknown});if(seen.size>entryLimit)stats.auditLimit=true;}}
 add(0,0);}
 for(let x1=1;x1<side-1;x1++)for(let x2=x1+1;x2<side;x2++)for(let y1=1;y1<side-1;y1++)for(let y2=y1+1;y2<side;y2++){
 const slots=[slot(0,y2,x2,side-y2),slot(x2,y1,side-x2,side-y1),slot(x1,0,side-x1,y1),slot(0,0,x1,y2),slot(x1,y1,x2-x1,y2-y1)];stats.splits++;
 if(!slots[1].opts||!slots[2].opts||!slots[3].opts)continue;
 if(slots[0].opts){stats.completeFrames++;subcase(slots,4);}if(slots[4].opts){stats.completeFrames++;subcase(slots,0);}if(stats.auditLimit)return {stats,rows:[...seen.values()]};}
 stats.distinctResiduals=seen.size;return {stats,rows:[...seen.values()]};
};
const event=(S,Y,input,limit,firstRoot=0,lastRoot=Infinity)=>{
 const P=input.map(([w,h,...rest],index)=>[Math.min(w,h),Math.max(w,h),index]).sort((a,b)=>b[1]-a[1]||b[0]-a[0]||a[2]-b[2]), ks=P.map(t=>t[0]), hs=P.map(t=>t[1]), n=P.length; if(n>30||P.reduce((v,q)=>v+q[0]*q[1],0)!==S*Y)throw Error('inventory');
 const all=(1<<n)-1,middle=n>>1,lower=(1<<middle)-1,hi=(1n<<BigInt(S+1))-1n,levels=new Int32Array(Y+1),trace=[],heightMemo=new Map(),dead=new Set();
 let nodes=0,profiles=0,geometry=0,roots=0,last=-1,interrupted=-1,capped=false,witness=null;
 function possible(m,width,H){if(!width)return true;if(!m||width>S||H<=0)return false;H=Math.min(H,hs[0]);let memo=heightMemo.get(H);if(!memo){memo=[new Map([[0,1n]]),new Map([[0,1n<<BigInt(S)]])];heightMemo.set(H,memo);}
 function bits(word,reverse){let t=memo[reverse].get(word);if(t!==undefined)return t;const b=word&-word,i=31-Math.clz32(b)+(reverse?middle:0),k=ks[i],p=bits(word^b,reverse);t=p;if(hs[i]<=H)t|=reverse?p>>BigInt(k):p<<BigInt(k);if(k<=H)t|=reverse?p>>BigInt(hs[i]):p<<BigInt(hs[i]);t&=hi;memo[reverse].set(word,t);return t;}return !!(bits(m&lower,0)&(bits(m>>>middle,1)>>BigInt(S-width)));}
 function recover(){const surface=new Int32Array(S),result=[];
 function put(m){geometry++;if(!m){witness=result.map(z=>[...z]);return true;}let y=Y,x=0;for(let i=0;i<S;i++)if(surface[i]<y){x=i;y=surface[i];}let end=x+1;while(end<S&&surface[end]===y)end++;
 for(const[i,y0,w,h] of trace){if(y0!==y||!(m&(1<<i))||x+w>end)continue;surface.fill(y+h,x,x+w);result.push([P[i][2],x,y,w,h]);if(put(m^(1<<i)))return true;result.pop();surface.fill(y,x,x+w);}return false;}return put(all);}
 function event(y,rem){if(++nodes>limit){capped=true;return;}let next=Y,released=0,key=rem+':';for(let z=y+1;z<Y;z++){if(!levels[z])continue;next=Math.min(next,z);released+=levels[z];if(!possible(rem,released,Y-next))return;key+=String.fromCharCode(z,levels[z]);}if(next===Y){if(!rem&&levels[Y]===S){profiles++;recover();}return;}if(dead.has(key))return;let before=profiles;fill(next,levels[next],rem,0);if(!witness&&!capped&&profiles===before){if(dead.size>180000)dead.clear();dead.add(key);}}
 function fill(y,w,rem,start){if(capped||witness||roots>=lastRoot&&y===0&&w>0)return;if(!w){if(y){event(y,rem);return;}let root=roots++;if(root<firstRoot||root>=lastRoot)return;event(0,rem);if(capped)interrupted=root;else last=root;return;}const later=rem&(-1<<start);if(!possible(later,w,Y-y))return;for(let v=later;v&&!capped&&!witness;v&=v-1){const bit=v&-v,i=31-Math.clz32(bit),k=ks[i];for(let turn=0;turn<1+(ks[i]!==hs[i]);turn++){const width=turn?hs[i]:k,h=turn?k:hs[i];if(width>w||y+h>Y||(!i&&2*y+h>Y))continue;levels[y+h]+=width;trace.push([i,y,width,h]);fill(y,w-width,rem^bit,i+1);trace.pop();levels[y+h]-=width;}}}
 fill(0,S,all,0);return {S,Y,firstRoot,lastRoot:Number.isFinite(lastRoot)?lastRoot:null,nodes,profiles,geometry,roots,last,interrupted,capped,witness};
};

const o=JSON.parse(fs.readFileSync(process.argv[2] || '90-closure-inventories.json','utf8'));
const triples=enumerateThree(90,o.raw,o.panels);
const res=solveTwo(90,o.raw,triples.jobs,event,150000);
if(res.pending.length||res.positive.length) throw Error('census changed');
console.log(JSON.stringify({three:triples.result,rectangles:res}));
const quads=enumerateFour(90,o.raw,o.panels);
for(const job of quads.rows){const ks=o.raw.filter((k,i)=>job.m>>i&1); const q=event(Math.min(job.w,job.h),Math.max(job.w,job.h),ks.map(k=>[k,k+1]),150000); if(q.witness||q.capped)throw Error('four-panel case changed');}console.log(JSON.stringify(quads.stats));
