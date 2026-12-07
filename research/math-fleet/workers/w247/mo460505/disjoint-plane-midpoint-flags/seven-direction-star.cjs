'use strict';
const assert=require('node:assert/strict');
const {models}=require('./pasch-cone-fillings.cjs');
function markedPlaneTables(m) {
 const out=new Map;const perm=v=>v.length?v.flatMap((x,i)=>perm(v.filter((_,j)=>i!==j)).map(w=>[x,...w])):[[]];
 for(const base of m.lines)for(const e of perm(base))for(let y=0;y<13;y++)if(!e.includes(y)){
 const v=[...e,y,...e.map(x=>m.op[x][y])],pos=new Map(v.map((x,i)=>[x,i]));
 for(let j=0;j<v.length;j++)for(let i=0;i<j;i++){const p=m.op[v[i]][v[j]];if(!pos.has(p)){pos.set(p,v.length);v.push(p);}}
 const t=v.map((x,i)=>v.map((z,j)=>i===j?i:pos.get(m.op[x][z]))),pas=m.pasches.find(P=>P.includes(base)&&P.flat().includes(y)),mark=pas?e.findIndex(x=>!pas.some(l=>l.includes(x)&&l.includes(y))):-1;
 out.set(t.flat().join(','),{mark,t});}return [...out.values()];
}
function satMatch(A,B,init,cyclic=true) {
 const m=new Map(init.map(([a,b])=>[a,b])),inv=new Map(init.map(([a,b])=>[b,a]));
 for(let it=0;it<=13;it++){const keys=[...m.keys()],sec=new Map,pending=[];
  for(let i=0;i<keys.length;i++)for(let j=0;j<i;j++){const a=keys[i],b=keys[j],u=A.t[a][b],v=B.t[m.get(a)][m.get(b)];
   if(m.has(u)||inv.has(v)){
    if(m.get(u)!==v||inv.get(v)!==u)return {ok:false,why:'line'};
    if(cyclic&&u>=3&&a>=3&&b>=3)return {ok:false,why:'mitre'};
    continue;}
   const tag=u*13+v;if(sec.has(tag))pending.push([u,v]);else sec.set(tag,true);
  }
  if(!pending.length)return {ok:true,switched:m.size-3,map:[...m]};
  for(const [u,v] of pending){if(m.has(u)||inv.has(v)){if(m.get(u)!==v)return {ok:false,why:'conflicting-closure'};continue;}
   m.set(u,v);inv.set(v,u);}
 }
 throw Error('closure loop');
}
function glue(T,choice){
 const n=51,K=Array.from({length:n},()=>new Int16Array(n).fill(-1)),faces=[];
 for(let f=0;f<6;f++){const k=f%3,a=f<3?[0,1,2,3+k,...[0,1,2].map(i=>6+3*i+k)]:[3,4,5,k,...[0,1,2].map(j=>6+3*k+j)];
  a.push(...[0,1,2,3,4,5].map(i=>15+6*f+i));const t=T[choice[f]].t;
  for(let i=0;i<13;i++)for(let j=0;j<i;j++){const x=a[i],y=a[j],z=a[t[i][j]];if(K[x][y]>=0&&K[x][y]!==z)throw Error('incidence');K[x][y]=K[y][x]=z;}faces.push(a);
 }return {K,faces};}

function numberOnBase(A){
 const lines=[];for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){const z=A.t[i][j];if(z>j)lines.push([i,j,z]);}
 const l=lines.find(p=>p.join(',')==='0,1,2');let count=0;
 for(let i=0;i<lines.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  const P=[l,lines[i],lines[j],lines[k]];if(new Set(P).size!==4)continue;const d=new Map;
  for(const x of P.flat())d.set(x,(d.get(x)||0)+1);if(d.size===6&&[...d.values()].every(x=>x===2))count++;}
 return count;}
function starTable(T){
 const pk=T.map(numberOnBase),init=Array.from({length:7},(_,i)=>[i,i]),rows={},total={};
 for(const [i,A] of T.entries())for(const [j,B] of T.entries())if(A.mark===B.mark){
  const r=satMatch(A,B,init),key=[A.mark<0?'blank':'marked',Math.min(pk[i],pk[j]),Math.max(pk[i],pk[j])].join('/');
  let tag='impossible';
  if(r.ok&&r.switched===5)tag='forcedEight';
  if(r.ok&&r.switched===4){let n=0;for(let x=7;x<13;x++)for(let y=7;y<13;y++){const s=satMatch(A,B,[...init,[x,y]]);if(s.ok&&s.switched===5)n++;}
    tag=n?'sevenOrEight':'exactlySeven';}
  rows[key]??={};rows[key][tag]=(rows[key][tag]||0)+1;total[tag]=(total[tag]||0)+1;
 }
 assert.equal(total.impossible,156);assert.equal(total.exactlySeven,208);assert.equal(total.forcedEight,36);assert.equal(total.sevenOrEight,48);
 return {rows,total};
}
function verifyWitness(T){
 const choice=[27,6,37,17,11,13],{K,faces}=glue(T,choice);assert.ok([0,1,2].every(i=>T[choice[i]].mark===0));
 const local=satMatch(T[choice[4]],T[choice[5]],Array.from({length:7},(_,i)=>[i,i]));assert.equal(local.switched,5);
 const cross=local.map.find(([x,y])=>x>=7);const added=[0,faces[4][cross[0]],faces[5][cross[1]]];assert.deepEqual(added,[0,40,46]);
 for(let i=0;i<3;i++)for(let j=0;j<i;j++){const u=added[i],v=added[j],w=added[3-i-j];assert.equal(K[u][v],-1);K[u][v]=K[v][u]=w;}
 const hulls=new Map,cache=new Map;let seeds=0;
 for(let z=2;z<51;z++)for(let y=1;y<z;y++)for(let x=0;x<y;x++){seeds++;
  if(K[x][y]===z)continue;let a=x,b=y,c=z;
  if(K[a][b]<0){a=x;b=z;c=y;if(K[a][b]<0){a=y;b=z;c=x;if(K[a][b]<0)continue;}}
  const v=[a,b,K[a][b],c],idx=new Map(v.map((q,i)=>[q,i])),ops=[];
  for(let j=1;j<v.length;j++)for(let i=0;i<j;i++){const u=K[v[i]][v[j]];if(u<0)continue;if(!idx.has(u)){idx.set(u,v.length);v.push(u);}ops.push([i,j,idx.get(u)]);}
  assert.ok(v.length<=13);if(v.length<=4)continue;
  const key=[...v].sort((a,b)=>a-b).join(',');if(hulls.has(key))continue;hulls.set(key,v);
  const shape=ops.join(';');if(cache.has(shape))continue;
  const feasible=T.some(({t})=>{const im=[0,1,2,3],used=new Set(im);
   for(const [i,j,k] of ops){const w=t[im[i]][im[j]];if(im[k]===undefined){if(used.has(w))return false;used.add(w);im[k]=w;}else if(im[k]!==w)return false;}
   return true;});assert.ok(feasible);cache.set(shape,true);
 }
 const S=[...hulls.values()],hist={};for(let i=0;i<S.length;i++){const v=S[i];hist[v.length]=(hist[v.length]||0)+1;
  for(let j=0;j<i;j++){const H=v.filter(x=>S[j].includes(x));assert.ok(H.length<=3);
   if(H.length===3){const [u,w,z]=H;assert.ok(K[u][w]===z||K[u][w]<0&&K[u][z]<0&&K[w][z]<0);}
  }}
 return {choice,added,initialTriples:seeds,nontrivialHulls:S.length,histogram:hist,distinctGenerationTraces:cache.size};
}
if (require.main === module) {
  const T=markedPlaneTables(models[0]);
  assert.equal(T.length,40);
  console.log(JSON.stringify({tables:starTable(T),witness:verifyWitness(T)},null,2));
}
module.exports = {markedPlaneTables, satMatch};
