import assert from 'node:assert/strict';
import fs from 'node:fs';
function c11Pairs(){
 const n=66,tr=(p,a)=>11*Math.floor(p/11)+(p%11+a)%11,pid=Array.from({length:n},()=>new Uint8Array(n)),pairs=[];
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){if(pid[i][j])continue;const id=pairs.length+1;let orbit=[];for(let a=0;a<11;a++){let x=tr(i,a),y=tr(j,a);if(pid[x][y])throw Error("pair");pid[x][y]=pid[y][x]=id;orbit.push([x,y]);}pairs.push(orbit);}
 return{pid,pairs};
}
function c11AnyFrames(short){
 const f=c11Pairs(),P=f.pid,used=new Uint8Array(196);
 for(const row of short)for(let i=0;i<6;i++)for(let j=0;j<i;j++)used[P[row[i]][row[j]]]=1;
 const options=[];for(let r=0;r<5;r++){const forbidden=short.map(b=>b[r+1]%11),free=Array.from({length:11},(_,x)=>x).filter(x=>!forbidden.includes(x)),pairs=[],out=[];
 function dfs(v){if(!v.length){const ps=Array.from({length:5},()=>[]),sz=Array(5).fill(0),cols=[];for(let[x,y]of pairs){let d=(y-x+11)%11;if(d>5){d=11-d;[x,y]=[y,x];}ps[d-1].push(11*r+y);sz[d-1]++;}for(const a of ps)for(let i=0;i<a.length;i++)for(let j=0;j<i;j++)cols.push(P[a[i]][a[j]]);if(new Set(cols).size===cols.length&&!cols.some(k=>used[k]))out.push({ps,sz,cols});return;}const x=v[0];for(let j=1;j<v.length;j++){pairs.push([x,v[j]]);dfs(v.slice(1,j).concat(v.slice(j+1)));pairs.pop();}}dfs(free);options.push(out);}
 return {P,short,used:[...used],options};
}
function fillC11Cols(pcols,remain,goal=5){
 const P=pcols.pid,pairs=pcols.pairs,L=Array.from(remain);let nodes=0,calls=0,first=null,chosen=[];
 function dfs(left){nodes++;if(!left){first=chosen.map(x=>x.slice());return true;}
   let anchor=null,domain=null,kmin=1e9;
   for(let i=1;i<=195;i++)if(L[i]){const [x,y]=pairs[i-1][0];if(x>=55||y>=55)throw Error('exterior pair');
    const v=[];for(let z=0;z<55;z++){const a=P[x][z],b=P[y][z];if(L[a]&&L[b]&&a!==b&&a!==i&&b!==i)v.push(z);}
    if(v.length<4)return false;if(v.length<kmin){kmin=v.length;anchor=[x,y,i];domain=v;}}
   const [u,v,e]=anchor,row=[u,v];L[e]=0;
   function extend(dom){calls++;if(row.length===6){chosen.push(row.slice());const yes=dfs(left-1);chosen.pop();return yes;}
    for(let i=0;i<=dom.length-(6-row.length);i++){const z=dom[i],ed=[];let ok=true;for(const x of row){const k=P[x][z];if(!L[k]||ed.includes(k)){ok=false;break;}ed.push(k);}if(!ok)continue;for(const j of ed)L[j]=0;row.push(z);const next=[];for(let j=i+1;j<dom.length;j++)if(L[P[z][dom[j]]])next.push(dom[j]);const hit=extend(next);row.pop();for(const j of ed)L[j]=1;if(hit)return true;}return false;}
   const hit=extend(domain);L[e]=1;return hit;
 }dfs(goal);return{nodes,calls,first};
}
function repairLayerChart(p,d,anchor,radius,limit=1e8,skip=new Set(),rng=0){
 const masks=d.options.map(v=>v.map((o,i)=>i)),row=Array.from({length:5},()=>[]),path=[],used=new Uint8Array(d.used),stats={nodes:0,seeds:0,newSeeds:0,bNodes:0,bCalls:0,stopped:false};let hit=null;
 if(rng){let z=rng;for(const a of masks)for(let j=a.length-1;j>0;j--){z=(1664525*z+1013904223)>>>0;let k=z%(j+1);[a[j],a[k]]=[a[k],a[j]];}}
 const last=new Map;for(let i of masks[4]){const k=d.options[4][i].sz.join(',');if(!last.has(k))last.set(k,[]);last.get(k).push(i);}
 function rec(r,h){stats.nodes++;if(r===5){stats.seeds++;const k=path.join(',');if(skip.has(k))return;skip.add(k);stats.newSeeds++;
 const rem=new Uint8Array(196);for(let j=1;j<=195;j++)if(!used[j]&&p.pairs[j-1][0][0]<55&&p.pairs[j-1][0][1]<55)rem[j]=1;
 const q=fillC11Cols(p,rem);stats.bNodes+=q.nodes;stats.bCalls+=q.calls;
 if(q.first){hit={path:path.slice(),base:[...d.short,...row.map((a,i)=>[55,56+i,...a]),...q.first]};}if(stats.newSeeds>=limit)stats.stopped=true;return;}
 const os=d.options[r],options=r===4?last.get(row.map(a=>4-a.length).join(','))||[]:h===radius?[anchor[r]]:masks[r];
 for(const i of options){const del=+(i!==anchor[r]);if(h+del>radius)continue;const q=os[i];if(q.sz.some((n,j)=>n+row[j].length>4))continue;const e=q.cols.slice();for(let j=0;j<5;j++)for(const x of q.ps[j])for(const y of row[j])e.push(p.pid[x][y]);const set=new Set(e);if(set.size!==e.length||e.some(z=>used[z]))continue;e.forEach(z=>used[z]=1);for(let j=0;j<5;j++)row[j].push(...q.ps[j]);path.push(i);rec(r+1,h+del);path.pop();for(let j=0;j<5;j++)row[j].length-=q.sz[j];e.forEach(z=>used[z]=0);if(hit||stats.stopped)return;}}
 rec(0,0);return{stats,hit};}
function proportionalFrames(){
 const A=[],seen=new Set;for(let a=1;a<=6;a++)for(let b=a+1;b<=7;b++)for(let c=b+1;c<=8;c++)for(let d=c+1;d<=9;d++)for(let e=d+1;e<=10;e++){const x=[a,b,c,d,e];if(seen.has(x.join(',')))continue;const orbit=new Set;for(let u=1;u<11;u++)orbit.add(x.map(q=>q*u%11).sort((a,b)=>a-b).join(','));for(const k of orbit)seen.add(k);A.push({x,n:orbit.size});}return A;
}
function allLinearFrames(){
 const canon=(a,b)=>{let out=null;for(const [X,Y]of [[a,b],[b,a],[a.map((x,i)=>(11-x)%11),b.map((x,i)=>(x-a[i]+11)%11)],[b.map((x,i)=>(x-a[i]+11)%11),a.map((x,i)=>(11-x)%11)],[b.map(x=>(11-x)%11),a.map((x,i)=>(x-b[i]+11)%11)],[a.map((x,i)=>(x-b[i]+11)%11),b.map(x=>(11-x)%11)]])for(let u=1;u<11;u++){const t=X.map((x,i)=>11*((u*x)%11)+(u*Y[i])%11).sort((x,y)=>x-y).map(x=>String.fromCharCode(33+x)).join('');if(out===null||t<out)out=t;}return out;};
 const F=[],seen=new Set;for(const {x:a}of proportionalFrames()){const b=[];function rec(used,delta){if(b.length===5){const k=canon(a,b);if(!seen.has(k)){seen.add(k);F.push({a:a.slice(),b:b.slice()});}return;}const i=b.length;for(let t=1;t<11;t++){let h=(t-a[i]+11)%11;if(!h||(used>>t&1)||(delta>>h&1))continue;b.push(t);rec(used|1<<t,delta|1<<h);b.pop();}}rec(0,0);}return F;
}
function seeds(a,b){return [Array(5).fill(0),a,b].map(xs=>[55,...xs.map((v,r)=>11*r+v)]);}
if(process.argv[2]==='frames'){
 const all=allLinearFrames();assert.equal(all.length,20772);
 for(const {a,b}of all)console.log([...a,...b].join(' '));
} else {
 const cols=c11Pairs(), answer=[];
 for(const [i,base]of proportionalFrames().entries())for(const t of [2,3]){
  const frame=c11AnyFrames(seeds(base.x,base.x.map(v=>t*v%11)));
  const z=repairLayerChart(cols,frame,[],5,1e8);
  assert(!z.stats.stopped);assert(!z.hit);
  answer.push({i,t,base:base.x,...z});
 }
 const expected=JSON.parse(fs.readFileSync(new URL('proportional.json',import.meta.url),'utf8'));
 assert.deepEqual(answer,expected);console.log(JSON.stringify({frames:answer.length,partialConfigurations:answer.reduce((s,z)=>s+z.stats.seeds,0)}));
}
