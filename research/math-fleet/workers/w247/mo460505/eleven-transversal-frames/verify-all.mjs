import fs from 'node:fs';
import assert from 'node:assert/strict';
import {c11Pairs,fillC11Cols,allLinearFrames} from './frames.mjs';
function allFastLayers(P){
 const types=Array(121),tables=new Map;
 function init(a,b){const s=11*a+b;if(types[s])return types[s];const options=[],by=new Map,free=Array.from({length:10},(_,i)=>i+1).filter(v=>v!==a&&v!==b),st=[[],[],[],[],[]];
  function rec(v){if(!v.length){let m=0;for(const t of st)for(let i=0;i<t.length;i++)for(let j=0;j<i;j++){const d=Math.abs(t[i]-t[j]),z=1<<Math.min(d,11-d);if(z&m)return;m|=z;}const row=st.map(x=>x.slice()),sz=row.map(x=>x.length),i=options.length,key=sz.reduce((s,x)=>5*s+x,0);options.push({row,sz});if(!by.has(key))by.set(key,new Uint32Array(4));by.get(key)[i>>5]|=1<<(i&31);return;}
   for(let j=1;j<v.length;j++){let x=v[0],y=v[j],d=(y-x+11)%11;if(d>5){[x,y]=[y,x];d=11-d;}st[d-1].push(y);rec(v.slice(1,j).concat(v.slice(j+1)));st[d-1].pop();}}rec(free);const mask=new Uint32Array(4);for(let i=0;i<options.length;i++)mask[i>>5]|=1<<(i&31);return types[s]={s,a,b,options,by,mask};}
 function link(a,b){const key=121*a.s+b.s;if(tables.has(key))return tables.get(key);const t=a.options.map(()=>new Uint32Array(4)),forbid=1|1<<((b.a-a.a+11)%11)|1<<((b.b-a.b+11)%11);
  for(let i=0;i<a.options.length;i++)for(let j=0;j<b.options.length;j++){let m=forbid,ok=true;outer:for(let s=0;s<5;s++)for(let x of a.options[i].row[s])for(let y of b.options[j].row[s]){const v=1<<((y-x+11)%11);if(v&m){ok=false;break outer;}m|=v;}if(ok)t[i][j>>5]|=1<<(j&31);}tables.set(key,t);return t;}
 return{init,link};
}
function fastLayerFrame(p,compute,a,b){
 const states=a.map((x,i)=>compute.init(x,b[i])),link=states.map((s,i)=>states.map((t,j)=>j>i?compute.link(s,t):null)),selection=Array(5).fill(-1),rem=[4,4,4,4,4],singles=[Array(5).fill(0),a,b].map(xs=>[55,...xs.map((v,j)=>11*j+v)]);
 const initial=new Uint8Array(196);for(let i=1;i<=195;i++)if(p.pairs[i-1][0].every(x=>x<55))initial[i]=1;
 function remove(q,x){for(let i=0;i<q.length;i++)if(q[i]<55)for(let j=0;j<i;j++)if(q[j]<55){const c=p.pid[q[i]][q[j]];if(!x[c])throw Error('repeated');x[c]=0;}}
 for(let q of singles)remove(q,initial);
 let nodes=0,seeds=0,bNodes=0,bCalls=0,hit=null;
 function check(){const rr=Array.from({length:5},(_,i)=>[55,56+i]);for(let i=0;i<5;i++){let z=states[i].options[selection[i]].row;for(let s=0;s<5;s++)for(let t of z[s])rr[s].push(11*i+t);}
  const av=initial.slice();for(let q of rr)remove(q,av);seeds++;const z=fillC11Cols(p,av);bNodes+=z.nodes;bCalls+=z.calls;if(z.first)hit=[...singles,...rr,...z.first];}
 function visit(r,cand){nodes++;let slots=cand[r];if(r===4){const m=states[4].by.get(rem.reduce((z,x)=>5*z+x,0));if(!m)return;for(let w=0;w<4;w++)for(let v=slots[w]&m[w];v;v&=v-1){selection[4]=32*w+31-Math.clz32(v&-v);check();if(hit)return;}return;}
  for(let w=0;w<4;w++)for(let v=slots[w];v;v&=v-1){let n=32*w+31-Math.clz32(v&-v);const z=states[r].options[n],sz=z.sz;if(sz.some((x,i)=>x>rem[i]))continue;const next=cand.slice();let ok=true;for(let j=r+1;j<5;j++){let M=link[r][j][n],c=cand[j],s=[M[0]&c[0],M[1]&c[1],M[2]&c[2],M[3]&c[3]];if(!(s[0]|s[1]|s[2]|s[3])){ok=false;break;}next[j]=s;}if(!ok)continue;for(let i=0;i<5;i++)rem[i]-=sz[i];selection[r]=n;visit(r+1,next);for(let i=0;i<5;i++)rem[i]+=sz[i];if(hit)return;}}
 visit(0,states.map(x=>x.mask));return{nodes,seeds,bNodes,bCalls,hit};
}
const frames=allLinearFrames();
const pairColumns=c11Pairs(), tables=allFastLayers(pairColumns);
const lines=fs.readFileSync(new URL('all-frames.csv',import.meta.url),'utf8').trim().split('\n').slice(1);
const start=process.argv[2]===undefined?0:Number(process.argv[2]), end=process.argv[3]===undefined?frames.length:Number(process.argv[3]);
assert(start>=0 && start<=end && end<=frames.length);
const totals=[0,0,0,0];
for(let id=start;id<end;id++){
 const f=frames[id],v=fastLayerFrame(pairColumns,tables,f.a,f.b);
 assert.equal(v.hit,null);
 const row=[id,v.nodes,v.seeds,v.bNodes,v.bCalls];
 assert.deepEqual(row,lines[id].split(',').map(Number));
 for(let j=0;j<4;j++)totals[j]+=row[j+1];
}
console.log(JSON.stringify({start,end,totals}));
