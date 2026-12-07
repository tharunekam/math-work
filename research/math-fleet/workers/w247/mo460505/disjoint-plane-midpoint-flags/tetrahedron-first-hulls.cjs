'use strict';
const assert=require('node:assert/strict');
const {models,range,choose,table}=require('./pasch-cone-fillings.cjs');
const facets=range(4).map(v=>range(4).filter(w=>w!==v)), edges=choose(range(4),2);
const edge=(a,b)=>4+edges.findIndex(e=>e.includes(a)&&e.includes(b));
const localEdges=[[0,1],[0,2],[1,2]];
const localEdge=(a,b)=>3+localEdges.findIndex(e=>e.includes(a)&&e.includes(b));
const permutations=a=>a.length?a.flatMap((x,i)=>permutations(a.filter((_,j)=>i!==j)).map(q=>[x,...q])):[[]];
function templates(m){
  const seen=new Map();
  for(const a of range(13))for(const b of range(13))for(const c of range(13)){
    if(a===b||b===c||c===a||m.op[a][b]===c)continue;
    const list=[a,b,c,m.op[a][b],m.op[a][c],m.op[b][c]],id=new Map(list.map((p,i)=>[p,i]));
    for(let j=0;j<list.length;j++)for(let i=0;i<j;i++){
      const p=m.op[list[i]][list[j]];if(!id.has(p)){id.set(p,list.length);list.push(p);}
    }
    const ll=m.lines.map(l=>l.map(p=>id.get(p)).sort((x,y)=>x-y)).sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2]);
    seen.set(JSON.stringify(ll),ll);
  }return [...seen.values()];
}
function signature(lines){
  const epsilon=lines.some(l=>l.join('')==='345');
  const pins=range(7).map((_,i)=>lines.filter(l=>l.includes(6+i)&&l.filter(p=>p<6).length===2).map(l=>l.filter(p=>p<6).join('')).sort());
  return [epsilon,pins.map(x=>x.join(',')).sort()];
}
const modelsT=models.map(templates),types=[],representatives=[],id=new Map(),hist=[[],[]];
for(const [m,ts] of modelsT.entries())for(const ll of ts){
  const sig=signature(ll),key=JSON.stringify(sig);
  if(!id.has(key)){id.set(key,types.length);types.push(sig);representatives.push(ll);}
  const i=id.get(key);hist[m][i]=(hist[m][i]||0)+1;
}
assert.deepEqual(modelsT.map(m=>m.length),[40,260]);assert.equal(types.length,8);
for(const a of hist)for(let i=0;i<8;i++)a[i]=a[i]||0;
const masks=range(4).map(i=>[...facets[i],...choose(facets[i],2).map(([a,b])=>edge(a,b))]);
const pop=range(1024).map(x=>{let c=0;while(x){x&=x-1;c++;}return c;});
const local=types.map(([eps,pins])=>masks.map(mp=>{
  const lineMasks=[[0,1,3],[0,2,4],[1,2,5],...(eps?[[3,4,5]]:[])].map(l=>l.reduce((s,j)=>s+(1<<mp[j]),0));
  const match=[null,...new Set(pins)].map(k=>k===null?null:(k?k.split(',').map(x=>(1<<mp[+x[0]])+(1<<mp[+x[1]])):[]));
  const domain=mp.reduce((s,x)=>s+(1<<x),0);
  return match.map((ar,k)=>range(1024).map(core=>{
    const part=core&domain;
    if(k===0){
      if(pop[part]>=4)return -1;
      if(pop[part]===3)return lineMasks.includes(part)?core:-1;
      if(pop[part]===2){const line=lineMasks.find(l=>(l&part)===part);return core|(line||0);}
    }else{
      if(pop[part]>=3)return -1;
      if(pop[part]===2)return ar.includes(part)?core:-1;
      if(pop[part]===1){const pair=ar.find(l=>l&part);return core|(pair||0);}
    }
    return core;
  }));
}));
function test(code){
  const ids=range(4).map((_,i)=>(code>>(3*i))&7);
  const F=ids.map((t,i)=>local[t][i]), domains=masks.map(mp=>mp.reduce((s,v)=>s+(1<<v),0));
  function bad(seed,pins) {
    let s=seed,old=-1;
    while(s!==old){old=s;for(let i=0;i<4;i++){s=F[i][pins[i]][s];if(s<0)return true;}}
    return false;
  }
  for(const cs of choose(range(10),3)){
    const v=cs.reduce((s,p)=>s+(1<<p),0);
    if(!domains.some(d=>(d&v)===v)&&bad(v,[0,0,0,0]))return false;
  }
  for(let i=0;i<4;i++)for(const cs of choose(range(10),2)){
    const v=(1<<cs[0])+(1<<cs[1]);if((domains[i]&v)===v)continue;
    for(let a=1;a<F[i].length;a++){const p=[0,0,0,0];p[i]=a;if(bad(v,p))return false;}
  }
  for(let i=0;i<4;i++)for(let j=0;j<i;j++)for(let x=0;x<10;x++){
    const v=1<<x;
    for(let a=1;a<F[i].length;a++)for(let b=1;b<F[j].length;b++){
      const p=[0,0,0,0];p[i]=a;p[j]=b;if(bad(v,p))return false;
    }
  }return true;
}
function relabel(sig,perm) {
  const map=[...perm,...localEdges.map(([a,b])=>localEdge(perm[a],perm[b]))];
  const [e,pins]=sig;
  const pp=pins.map(p=>p?p.split(',').map(w=>[map[+w[0]],map[+w[1]]].sort().join('')).sort().join(','):'').sort();
  return id.get(JSON.stringify([e,pp]));
}
// Independent check on one actual, uncompressed set of four 13-point
// multiplication tables for every tetrahedral orbit.
function nativeTableTest(code) {
  const known=new Map(), flags=Array(38).fill(0);
  for(let i=0;i<4;i++){
    const map=[...masks[i],...range(7).map(j=>10+7*i+j)];
    for(const p of map)flags[p]|=1<<i;
    for(const l of representatives[(code>>(3*i))&7]){
      const ll=l.map(p=>map[p]).sort((a,b)=>a-b);known.set(ll.join(','),ll);
    }
  }
  assert.equal(known.size,98);const op=table(known.values(),38);
  for(let a=0;a<38;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){
    if(flags[a]&flags[b]&flags[c])continue;
    const hull=[a,b,c],seen=new Uint8Array(38);seen[a]=seen[b]=seen[c]=1;
    for(let j=0;j<hull.length;j++)for(let k=0;k<j;k++){
      const p=op[hull[k]][hull[j]];
      if(p>=0&&!seen[p]){seen[p]=1;hull.push(p);}
    }
    if(hull.length>12)return false;
    for(let i=0;i<4;i++) {
      const q=hull.filter(p=>flags[p]&(1<<i));
      if(q.length>3||q.length===3&&op[q[0]][q[1]]!==q[2])return false;
    }
  }
  return true;
}
const acts=permutations(range(4)).map(g=>facets.map((v,i)=>{
  const to=facets[g[i]], perm=v.map(p=>to.indexOf(g[p]));
  return types.map(sig=>relabel(sig,perm)*8**g[i]);
}));
const seen=new Uint8Array(4096);let orbitCount=0,accepted=0,rejected=0,byTrue=range(5).map(()=>({pass:0,fail:0,forms:0}));
for(let code=0;code<4096;code++)if(!seen[code]){
  orbitCount++;const digits=range(4).map((_,i)=>(code>>(3*i))&7);
  const orbit=new Set(acts.map(g=>digits.reduce((v,n,i)=>v+g[i][n],0)));
  const valid=test(code);assert.equal(valid,nativeTableTest(code));
  for(const x of orbit){seen[x]=1;const d=range(4).map((_,i)=>(x>>(3*i))&7);
    const t=d.filter(k=>types[k][0]).length,weight=d.reduce((v,n)=>v*(hist[0][n]+hist[1][n]),1);
    byTrue[t][valid?'pass':'fail']+=weight;byTrue[t].forms++;if(valid)accepted+=weight;else rejected+=weight;
  }
}
assert.equal(accepted+rejected,300**4);assert.equal(orbitCount,218);assert.equal(rejected,66560000);
assert.ok(byTrue.every((b,t)=>t===3?b.pass===0:b.fail===0));
function fourPointHistograms(m) {
  const line = {}, cap = {};
  for (const subset of choose(range(13),4)) {
    const triangles = choose(subset,3);
    const onLine = triangles.some(([a,b,c])=>m.op[a][b]===c);
    const t = triangles.filter(([a,b,c])=>m.op[a][b]!==c &&
      m.op[m.op[a][b]][m.op[a][c]]===m.op[b][c]).length;
    const hist = onLine ? line : cap;
    hist[t] = (hist[t] || 0) + 1;
  }
  assert.ok(!line[2] && !line[3] && !line[4] && !cap[3] && !cap[4]);
  return {line,cap};
}
const localFourSets = models.map(fourPointHistograms);
console.log(JSON.stringify({markedTrianglesByModel:modelsT.map(x=>x.length),signatureHistograms:hist,
  boundaryTypes:types.length,tetrahedralSymmetryClasses:orbitCount,directFullTableCrossChecks:orbitCount,localFourSets,faceAssignments:300**4,
  firstHullPass:accepted,firstHullFail:rejected,byNumberOfCollinearMidpointTriples:byTrue},null,2));
