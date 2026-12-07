'use strict';
const assert=require('node:assert/strict');
const {readFileSync}=require('node:fs');
const {join}=require('node:path');
const {models}=require('./pasch-cone-fillings.cjs');
const {markedPlaneTables}=require('./seven-direction-star.cjs');
const {sixtyFive,localOptions,addLines,forcedHull}=require('./pentahedron-equality-geometry.cjs');
function code(points) {
  const [a,b,c]=[...points].sort((x,y)=>x-y);
  return 4225*a+65*b+c;
}
function points(w) {
  return [Math.floor(w/4225), Math.floor(w/65)%65, w%65];
}
function tableKey(table, permutation) {
  return table.lines.map(w=>code(points(w).map(x=>permutation[x]))).sort((x,y)=>x-y).join(",");
}
function flips(z, hosts) {
  const numbers = [...new Set(hosts.flatMap(h=>z.H[h].filter(x=>x>=45).map(x=>Math.floor((x-45)/2))))];
  return numbers.sort((a,b)=>a-b);
}
function flipPerm(numbers, mask) {
  const p=Array.from({length:65},(_,i)=>i);
  numbers.forEach((n,i)=>{if(mask & 2**i){const u=45+2*n;p[u]=u+1;p[u+1]=u;}});
  return p;
}
function canonicalDomains(z, tables, lookup) {
  const assigned=new Set(), result=[];
  for (const h of [0,1,2]) {
    const available=flips(z,[h]).filter(v=>!assigned.has(v));
    const seen=new Set(), representatives=[];
    for (const [i,t] of tables[h].entries()) if(!seen.has(i)){
      representatives.push(i);
      for(let b=0;b<2**available.length;++b) {
        const j=lookup[h].get(tableKey(t,flipPerm(available,b)));
        assert.notEqual(j,undefined);
        seen.add(j);
      }
    }
    assert.equal(seen.size,640);
    available.forEach(n=>assigned.add(n));
    result.push(representatives);
  }
  return result;
}
function filterTriples(z, tables, domains, proofs) {
  const selected=domains.map((ids,h)=>ids.map(i=>new Set(tables[h][i].lines)));
  const owners=new Map();
  const shared=new Set(z.lines.map(code));
  for(let h=0;h<3;++h)for(const t of selected[h])for(const l of t)if(!shared.has(l)){
    assert.ok(!owners.has(l)||owners.get(l)===h);
    owners.set(l,h);
  }
  const [na,nb,nc]=domains.map(a=>a.length), words=Math.ceil(nc/32);
  const forbidden=new Uint32Array(na*nb*words);
  for(const [seedCode,conditions] of proofs){
    const cell=addLines(z,conditions);
    assert.ok(cell);
    const proof=forcedHull(cell,points(seedCode));
    assert.equal(proof.reason,'foreign');
    const need=[[],[],[]];
    for(const l of conditions){assert.ok(owners.has(l));need[owners.get(l)].push(l);}
    const choices=selected.map((ts,h)=>ts.map((t,i)=>need[h].every(l=>t.has(l))?i:-1).filter(i=>i>=0));
    assert.ok(choices.every(a=>a.length>0));
    const mask=new Uint32Array(words);
    choices[2].forEach(i=>{mask[i>>5]|=1<<(i%32);});
    for(const i of choices[0])for(const j of choices[1]){
      const offset=words*(nb*i+j);
      for(let w=0;w<words;++w)forbidden[offset+w]|=mask[w];
    }
  }
  const allowed=[];
  for(let i=0;i<na;++i)for(let j=0;j<nb;++j)for(let k=0;k<nc;++k){
    if(!(forbidden[(nb*i+j)*words+(k>>5)]&(1<<(k%32)))){
      allowed.push([domains[0][i],domains[1][j],domains[2][k]]);
    }
  }
  return allowed;
}
function relabel(z, permutation) {
  const out=Array(65);
  const imageEdges=z.E.map(([a,b])=>z.E.findIndex(e=>e.includes(permutation[a])&&e.includes(permutation[b])));
  for(let t=0;t<10;++t){
    out[t]=imageEdges[t];
    for(let u=t+1;u<10;++u)if(z.disjoint(t,u))out[z.prod(t,u)]=z.prod(imageEdges[t],imageEdges[u]);
  }
  for(let i=0;i<5;++i)for(let j=0;j<4;++j)out[25+4*i+j]=25+4*permutation[i]+j;
  const triangles=[];
  for(let i=0;i<5;++i)for(let j=i+1;j<5;++j)for(let k=j+1;k<5;++k)triangles.push([i,j,k]);
  triangles.forEach((t,i)=>{
    const j=triangles.findIndex(s=>t.every(x=>s.includes(permutation[x])));
    out[45+2*i]=45+2*j;
    out[46+2*i]=46+2*j;
  });
  assert.equal(new Set(out).size,65);
  const names=new Set(z.planes.map(h=>[...h].sort((a,b)=>a-b).join(',')));
  assert.ok(z.planes.every(h=>names.has(h.map(x=>out[x]).sort((a,b)=>a-b).join(','))));
  const physical=new Set(z.lines.map(code));
  assert.ok(z.lines.every(l=>physical.has(code(l.map(x=>out[x])))));
  return out;
}
function fourthCompanion(z,tables,lookup,allowed) {
  const tripleKey=(a,b,c)=>640*(640*a+b)+c;
  const reflectionPairs=flips(z,[0,1,2]);
  assert.equal(reflectionPairs.length,6);
  const expanded=new Set();
  for(let b=0;b<64;++b){
    const p=flipPerm(reflectionPairs,b);
    const f=[0,1,2].map(h=>tables[h].map(t=>lookup[h].get(tableKey(t,p))));
    assert.ok(f.every(row=>row.every(x=>x!==undefined)));
    for(const [i,j,k] of allowed)expanded.add(tripleKey(f[0][i],f[1][j],f[2][k]));
  }
  const subsets=[[0,1,3],[0,2,3],[1,2,3]];
  const maps=subsets.map(sub=>{
    const omitted=[0,1,2,3].find(h=>!sub.includes(h));
    const perm=[0];
    [...sub,omitted].forEach((h,i)=>{perm[h+1]=i+1;});
    const p=relabel(z,perm);
    const rows=sub.map((h,i)=>tables[h].map(t=>lookup[i].get(tableKey(t,p))));
    assert.ok(rows.every(row=>row.every(x=>x!==undefined)));
    return rows;
  });
  const remaining=[allowed.length*640,0,0,0];
  for(const triple of allowed)for(let fourth=0;fourth<640;++fourth){
    const values=[...triple,fourth];
    for(let i=0;i<3;++i){
      const projected=subsets[i].map((h,j)=>maps[i][j][values[h]]);
      if(!expanded.has(tripleKey(...projected)))break;
      ++remaining[i+1];
    }
  }
  return {expanded:expanded.size,remaining};
}

function tripleCatalogue() {
  const planeTypes=models.map((m,type)=>markedPlaneTables(m).map(A=>({
    type, t:A.t, mark:A.mark<0 && A.t[4][5]===6?3:A.mark
  })));
  const geometry=sixtyFive('triangle');
  const options=planeTypes.map((_,i)=>localOptions(geometry,planeTypes,i));
  const all=options[0].map((r,i)=>[...r,...options[1][i]]);
  const id=flipPerm([],0);
  const lookup=all.map(ts=>new Map(ts.map((t,i)=>[tableKey(t,id),i])));
  assert.ok(lookup.every(idx=>idx.size===640));
  const domains=canonicalDomains(geometry,all,lookup);
  assert.deepEqual(domains.map(s=>s.length),[80,160,320]);
  const witnesses=JSON.parse(readFileSync(join(__dirname,'pentahedron-triangle-equality-traces.json'),'utf8'));
  assert.equal(witnesses.length,534);
  const allowed=filterTriples(geometry,all,domains,witnesses);
  assert.equal(allowed.length,474);
  return {geometry,all,lookup,allowed,witnesses};
}
if(require.main===module){
  const {geometry,all,lookup,allowed,witnesses}=tripleCatalogue();
  const fourth=fourthCompanion(geometry,all,lookup,allowed);
  assert.equal(fourth.expanded,30336);
  assert.equal(fourth.remaining[3],0);
  console.log(JSON.stringify({traceCount:witnesses.length,tripleChoices:80*160*320,
    normalizedTripleRemainder:allowed.length,...fourth},null,2));
}
module.exports={tripleCatalogue, tableKey, points, flips, flipPerm};
