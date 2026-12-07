'use strict';
const fs=require('node:fs'),path=require('node:path'),{gunzipSync}=require('node:zlib');
const raw=gunzipSync(fs.readFileSync(path.join(__dirname,'E335.bin.gz')));
if(raw.length!==958*70)throw Error('unexpected catalogue');
const tab=Array.from({length:256},(_,v)=>Array.from({length:8},(_,b)=>v>>b&1).join(''));
const words=Array.from({length:958},(_,i)=>Array.from(raw.subarray(i*70,i*70+70),b=>tab[b]).join(''));
function twoOutScreen(K,u,v,target=481,first=true,onValid=null) {
 const points=Array.from({length:16},(_,i)=>i).filter(i=>i!==u&&i!==v),E=new Set(K),t=(a,b,c)=>1<<a|1<<b|1<<c;
 const degree=points.map(i=>K.reduce((s,k)=>s+ +!!(k&1<<i),0));
 // A common point needs full degree at least target-P(17,13)=79.
 const capacity=degree.map(d=>d+1+13+4-(target-402));
 if(capacity.some(d=>d<0))return {feasible:false,nodes:0};
 const dmask=points.map(i=>points.map(j=>(E.has(t(i,j,u))?1:0)|(E.has(t(i,j,v))?2:0)));
 const f=points.map(i=>+E.has(t(i,u,v))),pop=[0,1,1,2],order=points.map((x,i)=>i).sort((a,b)=>capacity[a]-capacity[b]||dmask[b].reduce((s,x)=>s+pop[x],0)-dmask[a].reduce((s,x)=>s+pop[x],0)),B=new Int8Array(14).fill(-1),load=new Uint8Array(14),budget=K.length+161-target;
 let nodes=0,ans=null,solutions=0;
 function rec(k,cost,near){nodes++;const bonus=Math.max(0,2-near);
  if(cost>budget+bonus)return; if(k===14){solutions++;if(onValid)onValid({u,v,points,B:[...B],degree,score:K.length+161-cost+bonus});if(!ans)ans={outsiders:[u,v],nondoubled:[...B],points,forcedScore:K.length+161-cost+bonus};return;}
  let bound=0,viable=[],choice=order[k],minChoices=5;
  for(let j=k;j<14;j++){const i=order[j],poss=[];for(let b=0;b<4;b++){let h=0,ok=true;
    for(let l=0;l<k;l++){const a=order[l];if(dmask[i][a]&~(b|B[a])){h++;if(load[a]>=capacity[a]){ok=false;break;}}}
    if(ok&&h+pop[b]<=capacity[i])poss.push([b,h+pop[b]]);}
   if(!poss.length)return;
   bound+=Math.min(...poss.map(x=>x[1]));if(poss.length<minChoices){minChoices=poss.length;choice=i;viable=poss;}
  }if(cost+bound>budget+bonus)return;
  let j=order.indexOf(choice);[order[j],order[k]]=[order[k],order[j]];
  for(const [b,add] of viable.sort((a,b)=>a[1]-b[1])){const touched=[];for(let l=0;l<k;l++){const a=order[l];if(dmask[choice][a]&~(b|B[a])){load[a]++;touched.push(a);}}
   B[choice]=b;load[choice]=add;rec(k+1,cost+add,near+ +(b===0&&f[choice]));B[choice]=-1;for(const a of touched)load[a]--;if(first&&ans)break;}
  [order[j],order[k]]=[order[k],order[j]];
 }
 rec(0,0,0);return {feasible:!!ans,ans,nodes,solutions};
}
function heredBatch(words,lo,hi){
 let T=[];for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)for(let k=j+1;k<16;k++)T.push(1<<i|1<<j|1<<k);
 let tested=0,pass=0,nodes=0,flags=[];for(let o=lo;o<hi;o++){const K=T.filter((t,i)=>words[o][i]==='1');if(K.length!==335)throw Error('data');for(let u=0;u<16;u++)for(let v=u+1;v<16;v++){const x=twoOutScreen(K,u,v);tested++;nodes+=x.nodes;if(x.feasible){pass++;flags.push([o,u,v]);}}}
 return {lo,hi,tested,pass,nodes,flags};
}
function allLayouts(words,flags,lo,hi){const T=[];for(let a=0;a<16;a++)for(let b=a+1;b<16;b++)for(let c=b+1;c<16;c++)T.push(1<<a|1<<b|1<<c);
 let layouts=[],last=-1,K;for(let j=lo;j<hi;j++){const [o,u,v]=flags[j];if(o!==last){last=o;K=T.filter((_,i)=>words[o][i]==='1');}twoOutScreen(K,u,v,481,false,x=>layouts.push([o,u,v,x.B.reduce((s,b,i)=>s+b*4**i,0),x.score]));}return layouts;}
function colorLayout(K,row,target=481) {
 const [ord,u,v,packed]=row,pts=Array.from({length:16},(_,i)=>i).filter(i=>i!==u&&i!==v),B=pts.map((_,i)=>Math.floor(packed/4**i)%4),N=pts.reduce((s,i)=>s|1<<i,0),Q=new Set(K);
 const tri=(a,b,c)=>1<<a|1<<b|1<<c,pair=(a,b)=>1<<a|1<<b,pc=m=>m.toString(2).split('1').length-1;
 const hole=new Set,vars=new Map, dbl=new Set;
 for(let i=0;i<14;i++){for(let d=0;d<2;d++){const p=pair(pts[i],d? v:u);if(B[i]&1<<d)vars.set(p,vars.size);else dbl.add(p);}
 for(let j=0;j<i;j++){const p=pair(pts[i],pts[j]);if((Q.has(p|1<<u)&&!((B[i]|B[j])&1))||(Q.has(p|1<<v)&&!((B[i]|B[j])&2)))hole.add(p);else vars.set(p,vars.size);}}
 const f=pts.reduce((s,i,k)=>s+ +(B[k]===0&&Q.has(tri(i,u,v))),0),doubleUV=f<2,uv=pair(u,v),clauses=[];
 for(const t of K){if((t&uv)===uv){if(doubleUV){const i=31-Math.clz32(t^uv),p=pair(i,u),q=pair(i,v);if(dbl.has(p)&&dbl.has(q))continue;if(dbl.has(p)||dbl.has(q))return {stage:'uv',sat:false,nodes:0};clauses.push([vars.get(p),vars.get(q)]);}continue;}
 let pairs=[];for(let bits=t;bits;bits&=bits-1)pairs.push(t^(bits&-bits));if(pairs.some(p=>hole.has(p)))continue;
 let lits=pairs.filter(p=>!dbl.has(p)).map(p=>vars.get(p));if(lits.some(x=>x===undefined))throw Error('undefined variable');
 if(lits.length<=1)return {stage:'forced',sat:false,nodes:0};clauses.push(lits);
 }
 const parent=Array.from({length:vars.size},(_,i)=>i),xor=new Uint8Array(vars.size);
 function root(x){if(parent[x]!==x){let p=parent[x];parent[x]=root(p);xor[x]^=xor[p];}return parent[x];}
 for(const c of clauses)if(c.length===2){const [i,j]=c,a=root(i),b=root(j),d=xor[i]^xor[j]^1;if(a===b){if(d)return {stage:'parity',sat:false,nodes:0};}else{parent[a]=b;xor[a]=d;}}
 const hard=[];
 for(const c of clauses)if(c.length===3){let l=c.map(i=>2*root(i)+xor[i]);l=[...new Set(l)];if(l.some(a=>l.includes(a^1)))continue;if(l.length<2)return {stage:'collapsed',sat:false,nodes:0};hard.push(l);}
 const as=new Int8Array(vars.size).fill(-1);let nodes=0,ans;
 function search(a){nodes++;for(;;){let changed=false,best=5,choice=-1,freq=new Uint16Array(vars.size);
 for(const l of hard){let zero=false,one=false,open=[];for(let k of l){const val=a[k>>1];if(val<0)open.push(k);else if((val^(k&1))===1)one=true;else zero=true;}if(zero&&one)continue;if(!open.length)return false;
 if(open.length===1&&(zero||one)){const k=open[0];a[k>>1]=+(zero)^(k&1);changed=true;}else if(open.length<=best){if(open.length<best){best=open.length;freq.fill(0);choice=-1;}for(const k of open){const d=k>>1;freq[d]++;if(choice<0||freq[d]>freq[choice])choice=d;}}}
 if(changed)continue;if(choice<0){ans=a;return true;}for(const z of [0,1]){const b=a.slice();b[choice]=z;if(search(b))return true;}return false;}}
 const hit=search(as);if(!hit)return {stage:'dpll',nodes,sat:false};
 const out=K.filter(t=>!doubleUV||(t&uv)!==uv||!dbl.has(t^1<<u)||!dbl.has(t^1<<v));for(const i of pts)out.push(3<<16|1<<i);for(const p of dbl)out.push(1<<16|p,1<<17|p);
 if(doubleUV)out.push(1<<16|uv,1<<17|uv);for(const [p,j] of vars){let a=ans[root(j)];if(a<0)a=0;out.push(1<<(16+(a^xor[j]))|p);}
 if(out.length!==target)throw Error('unexpected witness '+out.length);
 const F=new Set(out);for(let i=0;i<18;i++)for(let j=i+1;j<18;j++)for(let k=j+1;k<18;k++)for(let l=k+1;l<18;l++){let q=tri(i,j,k)|1<<l;if([i,j,k,l].every(x=>F.has(q^1<<x)))throw Error('not admissible');}
 return {sat:true,stage:'witness',nodes,witness:{n:18,size:F.size,pair:[16,17],degree:14,edges:out,ord,u,v,packed}};
}
const data=heredBatch(words,0,958),layouts=allLayouts(words,data.flags,0,data.flags.length);
const T=[];for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)for(let k=j+1;k<16;k++)T.push(1<<i|1<<j|1<<k);
let last=-1,K,hist={};for(const r of layouts){if(r[4]!==481)throw Error('score');if(r[0]!==last){last=r[0];K=T.filter((_,i)=>words[last][i]==='1');}const x=colorLayout(K,r);hist[x.stage]=(hist[x.stage]||0)+1;if(x.sat)throw Error('481 found');}
if(data.tested!==114960||data.pass!==9817||data.nodes!==3061000||layouts.length!==15159||hist.uv!==12505||hist.parity!==2654)throw Error('totals');
const control=JSON.parse(fs.readFileSync(path.join(__dirname,'control-480.json')));
const hit=colorLayout(control.K,control.l,480);if(!hit.sat||hit.witness.size!==480||hit.nodes!==8)throw Error('positive control');
console.log(JSON.stringify({types:958,outsiderFlags:data.tested,firstPassNodes:data.nodes,survivingFlags:data.pass,spokeLayouts:layouts.length,parityContradictions:hist.parity,uvContradictions:hist.uv,positiveEdges:480,positiveNodes:hit.nodes}));
