import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
const here=fileURLToPath(new URL('.',import.meta.url)),read=p=>fs.readFileSync(path.join(here,p),'utf8'),m=Number(process.argv[2]||17);
function bhr(){const base=[[0,2,13,37,51,52],[0,5,10,15,60,65],[0,6,12,32,39,40],[0,21,22,38,43,55],[0,25,34,41,54,57],[2,3,21,33,49,60],[6,9,22,41,52,60],[20,22,24,26,28,65],[20,25,30,35,60,61],[40,42,44,46,48,65],[40,45,50,55,60,62]],grp=Array.from({length:20},(_,g)=>Array.from({length:66},(_,x)=>{if(x===65)return 65;if(x>=60)return 60+(x-60+g)%5;const y=x%20;return Math.floor(x/20)*20+10*((Math.floor(y/10)+Math.floor(g/10))%2)+(y%10+g%10)%10;}));const table=new Map,orbit=[];for(const b of base){const z=new Set;for(const h of grp){const q=b.map(x=>h[x]).sort((u,v)=>u-v);z.add(q.join(','));table.set(q.join(','),q);}orbit.push(z.size);}const C=[...table.values()],seen=new Set;for(const b of C)for(let i=0;i<6;i++)for(let j=0;j<i;j++){const k=66*b[i]+b[j];if(seen.has(k))throw Error('repeat');seen.add(k);}if(seen.size!==2145||C.length!==143)throw Error('incomplete');const pairRep=[];for(let a=0;a<66;a++)for(let b=0;b<a;b++){if(grp.every(g=>66*Math.max(g[a],g[b])+Math.min(g[a],g[b])>=66*a+b))pairRep.push([b,a]);}return{base,grp,C,orbit,pairRep};}
function validate(C,gen){const key=q=>q.slice().sort((a,b)=>a-b).join(','),set=new Set(C.map(key));let seen=new Set;for(const b of C)for(let i=0;i<6;i++)for(let j=0;j<i;j++){let k=key([b[i],b[j]]);if(b.length!==6||b[i]<1||b[j]<1||b[i]>66||b[j]>66||b[i]===b[j]||seen.has(k))throw Error('bad catalogue');seen.add(k);}if(seen.size!==2145||C.length!==143)throw Error('incomplete catalogue');for(const g of gen){if(new Set(g).size!==67||g.length!==67||g[0]!==0||C.some(b=>!set.has(key(b.map(x=>g[x])))))throw Error('bad generator');}const reps=[];for(let x=1;x<=66;x++){const orb=[x];for(let j=0;j<orb.length;j++)for(const g of gen)if(!orb.includes(g[orb[j]]))orb.push(g[orb[j]]);if(x===Math.min(...orb))reps.push(x);}return reps;}
function decompositions(C,ids,stop=1){const base=new Set(ids.map(i=>C[i].slice().sort((a,b)=>a-b).join(','))),pts=[...new Set(ids.flatMap(i=>C[i]))].sort((a,b)=>a-b),n=pts.length,t=Array.from({length:n},()=>new Int16Array(n).fill(-1));let pairs=0;for(const h of ids)for(const a of C[h])for(const b of C[h])if(a<b){let x=pts.indexOf(a),y=pts.indexOf(b);t[x][y]=t[y][x]=pairs++;}const cand=[],pi=[],opts=Array.from({length:pairs},()=>[]),q=[];function clique(items){if(q.length===6){const row=q.map(x=>pts[x]);if(base.has(row.join(',')))return;let edges=[];for(let i=0;i<6;i++)for(let j=0;j<i;j++)edges.push(t[q[i]][q[j]]);const id=cand.length;cand.push(row);pi.push(edges);edges.forEach(a=>opts[a].push(id));return;}for(let z=0;z<=items.length-(6-q.length);z++){const x=items[z];q.push(x);clique(items.slice(z+1).filter(y=>t[x][y]>=0));q.pop();}}clique(pts.map((_,i)=>i));let count=0,first=null,nodes=0;const u=new Uint8Array(pairs),selected=[];function dfs(){nodes++;if(selected.length===ids.length){count++;if(!first)first=selected.map(i=>cand[i]);return;}let s=null;for(let e=0;e<pairs;e++)if(!u[e]){const p=opts[e].filter(i=>pi[i].every(v=>!u[v]));if(!p.length)return;if(!s||p.length<s.length)s=p;}for(const i of s){selected.push(i);pi[i].forEach(v=>u[v]=1);dfs();pi[i].forEach(v=>u[v]=0);selected.pop();if(count>=stop)return;}}dfs();return{vertices:n,cliques:cand.length,nodes,count,first};}
const bn=bhr(),rows=read('../catalogues.txt').trim().split(/\r?\n/).map(s=>s.split(/\s+/).map(Number));
const C=[rows.slice(0,143),rows.slice(143,286),rows.slice(286),bn.C.map(q=>q.map(x=>x+1))];
const G=JSON.parse(read('../generators.json'));G.push(bn.grp.map(q=>[0,...q.map(x=>x+1)]));
for(let i=0;i<4;i++)assert.deepEqual(validate(C[i],G[i]),i===3?[1,21,41,61,66]:[1,2,15,28]);
const temp=fs.mkdtempSync(path.join(os.tmpdir(),'w247-catalogue-distance-'));
try{
 const program=path.join(temp,'check'),inputs=path.join(temp,'rows.txt');
 fs.writeFileSync(inputs,C.flat().map(q=>q.join(' ')).join('\n')+'\n');
 execFileSync(process.env.CXX||'c++',['-std=c++17','-O3',path.join(here,'support-search.cpp'),'-o',program]);
 const actual=[];for(const r of [2,3])for(let i=0;i<4;i++){
  const stdout=execFileSync(program,[inputs,String(m),String(r),String(i)],{encoding:'utf8',maxBuffer:134217728});
  const lines=stdout.trim().split(/\r?\n/),header=lines[0].split(' '),sets=lines.filter(s=>s.startsWith('SUPPORT ')).map(s=>s.split(' ').slice(1).map(Number));
  assert.equal(Number(header[1]),i+1);assert.equal(Number(header[3]),r);assert.equal(Number(header[5]),m);assert.equal(Number(header[13]),sets.length);
  const check={design:i+1,r,limit:m,starts:Number(header[7]),nodes:Number(header[9]),stoppingSets:sets.length,bySize:{},maxReplacementCliques:0,completeTrades:0};
  for(const ids of sets){const z=decompositions(C[i],ids);check.bySize[ids.length]=(check.bySize[ids.length]||0)+1;check.maxReplacementCliques=Math.max(check.maxReplacementCliques,z.cliques);check.completeTrades+=Number(z.count!==0);}
  assert.equal(check.completeTrades,0);actual.push(check);console.log(JSON.stringify(check));
 }
 assert.deepEqual(actual,JSON.parse(read('radius-'+m+'.json')));
}finally{fs.rmSync(temp,{recursive:true,force:true});}
