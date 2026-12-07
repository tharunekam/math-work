import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {source,domains,geometry,denseQuads,smallSpan,denseReduce,hyperGeometry,hyperBounds,splitSolve} from './generate-eight-strengthened.mjs';
function tuples(a,k){let r=[];function visit(i,t){if(t.length===k){r.push(t);return;}for(let j=i;j<=a.length-k+t.length;j++)visit(j+1,[...t,a[j]]);}visit(0,[]);return r;}

function markedDefects(X,base,z,y,G){const positive=[...new Set([...X,...base.flatMap(p=>p.q),...(y?[y]:[])])],dense=[...X.slice(0,5),...positive.filter(v=>!X.includes(v))],q=[...base];for(let v of denseQuads(dense,G))if(!q.some(p=>v.every(w=>p.q.includes(w))))q.push(G.plane(v));
 let ordinary=new Set(q.flatMap(p=>p.ord)),radial=new Set(positive.flatMap(v=>G.sec(z,v))),out=[];
 for(let [v,w]of tuples(dense,2))if(!q.some(p=>p.q.includes(v)&&p.q.includes(w))&&G.sec(v,w).some(o=>ordinary.has(o)||radial.has(o)))out.push([v,w]);return out;}

function fixtureSolids(X,Q,G){let dense=[...X.slice(0,5),...new Set(Q.flatMap(q=>q.q).filter(u=>!X.includes(u)))],seen=new Set(),list=[];
 for(let triple of tuples(dense,3)){let A=smallSpan(triple,G);if(A.length!==27)throw Error('rank three');let used=new Uint8Array(G.N);for(let v of A)used[G.norm[v]]=1;
 for(let w=1;w<G.N;w++)if(G.norm[w]===w&&!used[w]){let s=new Set(A.map(v=>G.norm[v]));s.delete(0);for(const a of A){let u=G.norm[G.add(w,a)];used[u]=1;s.add(u);}if(s.size!==40)throw Error('rank four');let key=[...s].sort((a,b)=>a-b).join(',');
 if(seen.has(key))continue;seen.add(key);let cap=5-dense.filter(v=>s.has(v)).length;if(cap<0)throw Error('invalid known dense geometry');list.push({q:[...s],cap,basis:[...triple,w]});}}return list;}

function geometricRows(X,Q,z,D,G,flats){let K=[...new Set([...X,...Q.flatMap(p=>p.q)])],H=X.slice(0,5),j=Q.filter(q=>!q.q.some(v=>X.slice(5).includes(v))).length;
 const initial=markedDefects(X,Q,z,null,G),ex=D.map(y=>markedDefects(X,Q,z,y,G)),cuts=[],loc=new Map(D.map((y,i)=>[y,i]));
 function add(values,cap,desc){if(values.reduce((a,b)=>a+b,0)>cap)cuts.push({values,cap,desc});}
 for(let tag of ['dense','maximum']){let relevant=p=>tag==='dense'||p.some(v=>H.includes(v)),cap=(tag==='dense'?2:2-j)-initial.filter(relevant).length;add(Uint8Array.from(D,(y,i)=>ex[i].filter(p=>p.includes(y)&&relevant(p)).length),cap,['defect',tag]);}
 function addSet(points,cap,desc){let matched=points.filter(v=>loc.has(v));if(matched.length<=cap)return;let a=new Uint8Array(D.length);for(let y of matched)a[loc.get(y)]=1;cuts.push({values:a,cap,desc});}
 for(let v of [...K,z]){let seen=new Set();for(let y of D)if(!seen.has(y)){let line=[y,...G.sec(v,y)];for(let a of line)seen.add(a);addSet(line,1,['line',v,y]);}}
 for(let [a,b]of [...tuples(H,2),...H.map(v=>[v,z])]){let line=[a,b,...G.sec(a,b)],seen=new Set(line),A=[0,...line.flatMap(u=>[u,G.opposite[u]])];for(let y of D)if(!seen.has(y)){
 let plane=[...line,...A.map(t=>G.norm[G.add(y,t)])];for(let u of plane)seen.add(u);addSet(plane,1,['pencil',a,b,y]);}}
 for(let f of flats)addSet(f.q,f.cap,['solid',...f.basis]);return cuts;}

export {fixtureSolids,geometricRows};
if(process.argv[1]&&path.resolve(process.argv[1])===fileURLToPath(import.meta.url)){
 const start=Number(process.argv[2]||0),end=Number(process.argv[3]||domains.length);
 const save=process.argv[4];if(!Number.isInteger(start)||!Number.isInteger(end)||start<0||start>=end||end>domains.length)throw Error('range');
 const open=new Set(JSON.parse(fs.readFileSync(new URL('eight-strengthened-ledger.json',import.meta.url),'utf8')).filter(v=>!v.rows&&v.empty===undefined).map(v=>v.index));
 const G=geometry(7),hg=hyperGeometry(G),stored=new Map();let done=new Set();
 if(save&&fs.existsSync(save)){for(let s of fs.readFileSync(save,'utf8').trim().split('\n').filter(Boolean)){let r=JSON.parse(s);if(r.index<start||r.index>=end||!open.has(r.index)||done.has(r.index))throw Error('invalid previous checkpoint');done.add(r.index);}}
 for(let i=start;i<end;i++)if(open.has(i)&&!done.has(i)){
  const {X,Q,z,D}=source(i),planes=Q.map(q=>G.plane(q)),pool=denseReduce(X,planes,z,D,G).pool,id=domains[i][0];
  if(!stored.has(id))stored.set(id,fixtureSolids(X,planes,G));
  const matrix=hyperBounds(X,planes,z,pool,G,hg,true);matrix.extra=geometricRows(X,planes,z,pool,G,stored.get(id));
  let outcome;try{outcome=splitSolve(matrix,{rounds:45});}catch(e){outcome={numericalFailure:e.message};}
  let line=JSON.stringify({index:i,source:id,pivot:z,pool:pool.length,extra:matrix.extra.length,...outcome});
  if(save)fs.appendFileSync(save,line+'\n');console.log(line);
 }
}
