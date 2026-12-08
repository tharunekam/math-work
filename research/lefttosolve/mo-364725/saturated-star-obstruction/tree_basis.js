'use strict';
const assert=require('node:assert/strict');
const key=a=>a.slice().sort((x,y)=>x-y).join(',');
const facets=a=>a.map((_,i)=>a.filter((_,j)=>j!==i));
function closure(tops,n){const sets=Array.from({length:n},()=>new Map());for(const t of tops)for(let b=1;b<1<<t.length;b++){const f=t.filter((_,i)=>b>>i&1).sort((x,y)=>x-y);sets[f.length-1].set(key(f),f);}return sets.map(s=>[...s.values()].sort((a,b)=>key(a).localeCompare(key(b),'en')));}
const walk=[0,1,2,3,0,1,2,3,0,3,2,1,0],tops=[];
for(let i=0;i<12;i++){const u=4+i,v=4+(i+1)%12;tops.push([u,v,walk[i+1]],[u,walk[i],walk[i+1]],[16,u,v]);}
const id=new Map(closure(tops,3).flat().map((f,i)=>[key(f),i])),sub=[];
for(const t of closure(tops,3)[2])for(const e of facets(t))for(const v of e)sub.push([id.get(key([v])),id.get(key(e)),id.get(key(t))]);
const [vertices,edges,triangles]=closure(sub,3),n=vertices.length;
const parent=Array.from({length:n},(_,i)=>i);function root(i){while(parent[i]!==i)i=parent[i];return i;}
const tree=[],off=[];for(const e of edges){const a=root(e[0]),b=root(e[1]);if(a===b)off.push(e);else{parent[a]=b;tree.push(e);}}
assert.equal(tree.length,n-1);assert.equal(off.length,triangles.length);
function bd(rows,cols){const ids=new Map(rows.map((f,i)=>[key(f),i]));return cols.map(c=>new Map(facets(c).map((f,j)=>[ids.get(key(f)),j%2?-1n:1n]).filter(([i])=>i!==undefined)));}
function pivots(input){const c=input.map(x=>new Map(x));const rows=[],cols=c.map((_,i)=>i);let sign=1n;for(let k=0;k<c.length;k++){let j=k,p;for(;j<c.length;j++){p=[...c[j]].find(([,v])=>v===1n||v===-1n);if(p)break;}assert(p,'unit pivot absent');if(j!==k){[c[k],c[j]]=[c[j],c[k]];[cols[k],cols[j]]=[cols[j],cols[k]];sign=-sign;}const [i,z]=p;rows.push(i);sign*=z;for(let l=k+1;l<c.length;l++){const q=c[l].get(i);if(q===undefined)continue;for(const [h,w] of c[k]){const x=(c[l].get(h)||0n)-q*z*w;if(x===0n)c[l].delete(h);else c[l].set(h,x);}}}for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++)if(rows[i]>rows[j])sign=-sign;return {rows:rows.slice().sort((a,b)=>a-b),det:Number(sign)};}
const base=pivots(bd(off,triangles));
const K=closure(sub.flatMap(t=>[t.concat(n),t.concat(n+1)]),4),R=K[1],M=K[2],U=K[3];
const H=off.flatMap(e=>[e.concat(n),e.concat(n+1)]).sort((a,b)=>key(a).localeCompare(key(b),'en'));
const G=triangles.concat(tree.flatMap(e=>[e.concat(n),e.concat(n+1)])).sort((a,b)=>key(a).localeCompare(key(b),'en'));
assert.equal(G.length,424);assert.equal(H.length,U.length);assert.equal(new Set(G.concat(H).map(key)).size,M.length);
const upper=pivots(bd(H,U)),lower=pivots(bd(R,G));assert.equal(lower.rows.length,424);
const receipt={vertices:n,treeEdges:tree,baseTriangles:triangles.length,baseNonTreeMinor:base.det,physicalLowerColumns:G.length,physicalUpperPivotRows:H.length,upperMinor:upper.det,lowerMinor:lower.det,lowerRows:lower.rows.map(i=>R[i]),lowerColumns:G};
console.log(JSON.stringify(receipt));
