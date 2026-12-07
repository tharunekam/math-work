'use strict';
const assert = require('node:assert/strict');
const {models} = require('./pasch-cone-fillings.cjs');

function colorFrames(model) {
  const rows = new Map();
  for(let p=0;p<13;p++) for(let q=0;q<13;q++) if(p!==q)
  for(let u=0;u<13;u++) if(u!==p && u!==q)
  for(let v=0;v<13;v++) if(v!==u && v!==p && v!==q) {
    const r = [model.op[p][u],model.op[p][v],model.op[q][u],model.op[q][v]];
    const key = r.join(',');
    if(!rows.has(key)) rows.set(key,{r,frames:[]});
    rows.get(key).frames.push([p,q,u,v]);
  }
  return rows;
}

function octahedronEdges(a,b,r) {
  const E = [];
  for(let i=0;i<2;i++) for(let j=0;j<2;j++){
    E.push([i,2+j,[a,b][i][j]], [i,4+j,[a,b][i][2+j]], [2+i,4+j,r[2*i+j]]);
  }
  return E;
}

function fillOppositeEdges(base,mask,model) {
  const E = [...base];
  const color=(i,j)=>base.find(([a,b])=>a===i&&b===j || a===j&&b===i)[2];
  for(let k=0;k<3;k++) if(mask & 1<<k){
    const x=2*k, y=x+1;
    const others=[0,1,2,3,4,5].filter(v=>v!==x && v!==y);
    const products=others.map(v=>model.op[color(x,v)][color(y,v)]);
    const candidate=products[0];
    if(!products.every(v=>v===candidate)) return null;
    if(E.some(([i,j,c])=>(i===x||i===y||j===x||j===y)&&c===candidate)) return null;
    E.push([x,y,candidate]);
  }
  return E;
}

function pencilComponents(model,E) {
  const components=[];
  for(const L of model.lines){
    const parent=[0,1,2,3,4,5];
    const root=i=>{while(i!==parent[i])i=parent[i];return i;};
    for(const [a,b,c] of E)if(L.includes(c))parent[root(a)]=root(b);
    if(E.some(([a,b,c])=>root(a)===root(b)&&!L.includes(c)))return null;
    for(let i=0;i<6;i++)if(root(i)===i){
      const V=parent.map((_,j)=>j).filter(x=>root(x)===i);
      if(V.length<3)continue;
      const edges=E.filter(([a,b])=>V.includes(a)&&V.includes(b))
        .map(([a,b,c])=>[V.indexOf(a),V.indexOf(b),L.indexOf(c)]);
      components.push({n:V.length,edges});
    }
  }
  return components;
}

function cubicTables() {
  const out=[];
  for(const M of models)for(const L of M.lines)for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){
    const colors=[L[i],L[j],L[3-i-j]];
    const V=Array.from({length:13},(_,x)=>x).filter(p=>!L.includes(p));
    out.push(V.map(x=>colors.map(c=>V.indexOf(M.op[x][c]))));
  }
  assert.equal(out.length,312);
  return out;
}

function embeds(component,table,start) {
  const {n,edges}=component, image=Array(n).fill(-1), inverse=Array(10).fill(-1);
  image[0]=start;inverse[start]=0;
  let more=true;
  while(more){
    more=false;
    for(const [a,b,c] of edges)for(const [u,v] of [[a,b],[b,a]]) if(image[u]>=0){
      const w=table[image[u]][c];
      if(image[v]===w)continue;
      if(image[v]>=0||inverse[w]>=0)return false;
      image[v]=w;inverse[w]=v;more=true;
    }
  }
  assert.ok(image.every(v=>v>=0));
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)
    if(!edges.some(([a,b])=>a===i&&b===j||a===j&&b===i)&&table[image[i]].includes(image[j]))return false;
  return true;
}

function actualPencil(component,tables,cache) {
  const key=component.edges.map(e=>e.join('')).sort().join('.');
  if(!cache.has(key)){
    const possible=tables.some(T=>T.some((_,a)=>embeds(component,T,a)));
    cache.set(key,possible);
  }
  return cache.get(key);
}

function netPasch(M,a,b,r) {
  const A=[r[0],r[1]], B=[a[2],a[3]], C=[a[0],a[1]];
  assert.ok(r[0]===r[3] && r[1]===r[2]);
  assert.deepEqual(b,[a[1],a[0],a[3],a[2]]);
  assert.equal(new Set([...A,...B,...C]).size,6);
  for(let i=0;i<2;i++)for(let j=0;j<2;j++)assert.equal(M.op[A[i]][B[j]],C[i^j]);
  return [...A,...B,...C].sort((x,y)=>x-y).join('.');
}

function census() {
  const tables=cubicTables(),cache=new Map(),records=[];
  for(const [type,M] of models.entries()){
    const count={},pasches=new Map();
    for(const {r,frames} of colorFrames(M).values())for(const a of frames)for(const b of frames){
      if([[a[0],b[0],r[0],r[1]],[a[1],b[1],r[2],r[3]],[a[2],b[2],r[0],r[2]],[a[3],b[3],r[1],r[3]]].some(v=>new Set(v).size!==4))continue;
      const base=octahedronEdges(a,b,r);
      for(const mask of [0,1,3,7]){
        const E=fillOppositeEdges(base,mask,M);if(!E)continue;
        const values=count[mask]||(count[mask]=[0,0,0]);++values[0];
        const components=pencilComponents(M,E);if(!components)continue;++values[1];
        if(!components.every(c=>actualPencil(c,tables,cache)))continue;
        ++values[2];assert.equal(mask,0);
        const key=netPasch(M,a,b,r);pasches.set(key,1+(pasches.get(key)||0));
      }
    }
    const actual=new Set(M.pasches.map(p=>[...new Set(p.flat())].sort((x,y)=>x-y).join('.')));
    assert.deepEqual(new Set(pasches.keys()),actual);
    assert.ok([...pasches.values()].every(v=>v===24));
    assert.deepEqual(count,type===0?{0:[34632,14664,312],1:[1248,624,0]}:
      {0:[34320,14832,192],1:[432,384,0]});
    records.push({type,count,pasches:pasches.size,labellingsPerPasch:24});
  }
  return records;
}
if(require.main===module)console.log(JSON.stringify(census(),null,2));
module.exports={census};
