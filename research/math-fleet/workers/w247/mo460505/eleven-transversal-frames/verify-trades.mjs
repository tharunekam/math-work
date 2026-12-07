import fs from 'node:fs';
import assert from 'node:assert/strict';
import {c11Pairs,fillC11Cols} from './frames.mjs';
function mixedFrameLayers(){
 const types=new Map,tables=new Map;
 function init(T){const coords=T.flat().sort((a,b)=>a-b);if(coords.length!==3||new Set(coords).size!==3)throw Error('three consumed');
 const prohibited=new Set;for(const q of T)for(let i=0;i<q.length;i++)for(let j=0;j<i;j++){let d=Math.abs(q[i]-q[j]);d=Math.min(d,11-d);if(prohibited.has(d))throw Error('repeated');prohibited.add(d);}
 const s=coords.join(',')+'/'+[...prohibited].sort().join(',');if(types.has(s))return types.get(s);
 const st=[[],[],[],[],[]],options=[],by=new Map,free=Array.from({length:11},(_,i)=>i).filter(v=>!coords.includes(v));
 function rec(v){if(!v.length){let m=0;for(let d of prohibited)m|=1<<d;for(const t of st)for(let i=0;i<t.length;i++)for(let j=0;j<i;j++){const d=Math.abs(t[i]-t[j]),z=1<<Math.min(d,11-d);if(m&z)return;m|=z;}
  const row=st.map(x=>x.slice()),sz=row.map(x=>x.length),i=options.length,key=sz.reduce((s,x)=>5*s+x,0);options.push({row,sz});if(!by.has(key))by.set(key,new Uint32Array(4));by.get(key)[i>>5]|=1<<(i&31);return;}
 for(let j=1;j<v.length;j++){let x=v[0],y=v[j],d=(y-x+11)%11;if(d>5){[x,y]=[y,x];d=11-d;}st[d-1].push(y);rec(v.slice(1,j).concat(v.slice(j+1)));st[d-1].pop();}}rec(free);const mask=new Uint32Array(4);for(let i=0;i<options.length;i++)mask[i>>5]|=1<<(i&31);const state={s:types.size,options,by,mask};types.set(s,state);return state;}
 function link(a,b,forbid){const key=[a.s,b.s,forbid].join(',');if(tables.has(key))return tables.get(key);const t=a.options.map(()=>new Uint32Array(4));
 for(let i=0;i<a.options.length;i++)for(let j=0;j<b.options.length;j++){let m=forbid,ok=true;outer:for(let s=0;s<5;s++)for(let x of a.options[i].row[s])for(let y of b.options[j].row[s]){const v=1<<((y-x+11)%11);if(v&m){ok=false;break outer;}m|=v;}if(ok)t[i][j>>5]|=1<<(j&31);}
 if(tables.size>=10000)tables.delete(tables.keys().next().value);tables.set(key,t);return t;}
 return {init,link};
}
function mixedLayerFrame(p,compute,singles){
 const T=Array.from({length:5},(_,r)=>singles.map(q=>q.filter(x=>x<55&&Math.floor(x/11)===r).map(x=>x%11)));
 const states=T.map(t=>compute.init(t)),link=states.map(()=>Array(5));
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){let forbidden=0;for(let s=0;s<3;s++)for(const a of T[i][s])for(const b of T[j][s]){
 let v=1<<((b-a+11)%11);if(forbidden&v)return null;forbidden|=v;}link[i][j]=compute.link(states[i],states[j],forbidden);}
 const selection=Array(5).fill(-1),rem=[4,4,4,4,4];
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
function frameTrade(a,b,u,v,ka,kb){const R=[Array(5).fill(0),a,b].map(xs=>[55,...xs.map((x,r)=>11*r+x)]);[R[ka][u+1],R[kb][v+1]]=[R[kb][v+1],R[ka][u+1]];return R;}
const p=c11Pairs(), original=JSON.parse(fs.readFileSync(new URL('proportional.json',import.meta.url),'utf8'));
const result=[];
for(const f of original){
 const tables=mixedFrameLayers(), a=f.base,b=a.map(x=>x*f.t%11);
 const packet={i:f.i,t:f.t,invalid:0,valid:0,seeds:0,nodesB:0,callsB:0,hit:null};
 for(let u=0;u<5;u++)for(let v=0;v<5;v++)if(u!==v)for(let x=0;x<3;x++)for(let y=x+1;y<3;y++){
  const frame=frameTrade(a,b,u,v,x,y),test=mixedLayerFrame(p,tables,frame);
  if(test===null){packet.invalid++;continue;}assert.equal(test.hit,null);
  packet.valid++;packet.seeds+=test.seeds;packet.nodesB+=test.bNodes;packet.callsB+=test.bCalls;
 }
 result.push(packet);
}
assert.deepEqual(result,JSON.parse(fs.readFileSync(new URL('traded-proportional.json',import.meta.url),'utf8')));
console.log(JSON.stringify(result));
