'use strict';
const assert=require('node:assert/strict');
const range=n=>Array.from({length:n},(_,i)=>i);
const key=s=>[...s].sort((a,b)=>a-b).join(',');
function choose(a,k,start=0,p=[],out=[]) {
  if(k===0)out.push(p);
  else for(let i=start;i<=a.length-k;i++)choose(a,k-1,i+1,[...p,a[i]],out);
  return out;
}
function perms(a) {
  return a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(y=>[x,...y])):[[]];
}
function table(lines,n) {
  const op=range(n).map(()=>new Int16Array(n).fill(-1));
  for(const [a,b,c] of lines)for(const [x,y,z] of [[a,b,c],[b,c,a],[c,a,b]]) {
    assert.ok(op[x][y]===-1||op[x][y]===z);
    op[x][y]=op[y][x]=z;
  }return op;
}
function pasches(lines) {
  return choose(lines,4).filter(f=>{
    const degrees=new Map();
    for(const x of f.flat())degrees.set(x,1+(degrees.get(x)||0));
    return degrees.size===6&&[...degrees.values()].every(x=>x===2);
  });
}
const points=range(13), edges=choose(range(4),2);
const stars=range(4).map(v=>range(6).filter(e=>edges[e].includes(v)));
const cyclic=points.flatMap(i=>[[0,1,4],[0,2,7]].map(l=>l.map(x=>(x+i)%13)));
const traded=pasches(cyclic)[0], old=new Set(traded.map(key));
const pairs=new Set(traded.flatMap(l=>choose(l,2).map(key)));
const inverse=choose([...new Set(traded.flat())],3).filter(l=>!old.has(key(l))&&choose(l,2).every(p=>pairs.has(key(p))));
assert.equal(inverse.length,4);
const noncyclic=cyclic.filter(l=>!old.has(key(l))).concat(inverse);
function label(model,anchors) {
  const order=[...anchors], id=new Map(order.map((x,i)=>[x,i]));
  for(let j=0;j<order.length;j++)for(let i=0;i<j;i++) {
    const z=model.op[order[i]][order[j]];
    if(!id.has(z)){id.set(z,order.length);order.push(z);}
  }
  assert.equal(order.length,13);
  return model.lines.map(l=>l.map(x=>id.get(x)).sort((a,b)=>a-b))
    .sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
}
function modelData(lines) {
  const m={lines,op:table(lines,13),pasches:pasches(lines)}, roots=new Map(), ends=new Map();
  for(const z of points)for(const l of lines)if(!l.includes(z))for(const p of perms(l)) {
    const ll=label(m,[z,...p,...p.map(x=>m.op[z][x])]), op=table(ll,13);
    const mask=range(8).filter(s=>{
      const [a,b,c]=range(3).map(i=>1+i+3*((s>>i)&1));return op[a][b]===c;
    });roots.set(JSON.stringify(ll),{lines:ll,mask});
  }
  for(const f of m.pasches)for(const ff of perms(f)) {
    const ll=label(m,edges.map(([a,b])=>ff[a].find(p=>ff[b].includes(p))));
    ends.set(JSON.stringify(ll),ll);
  }
  return {...m,roots:[...roots.values()],ends:[...ends.values()]};
}
const models=[modelData(cyclic),modelData(noncyclic)];
assert.deepEqual(models.map(m=>[m.roots.length,m.ends.length]),[[40,8],[260,32]]);

function makeCone(flip,choice) {
  const faces=[], all=new Map();let next=13;
  function add(lines,map) {
    faces.push(new Set(map));const ll=lines.map(l=>l.map(i=>map[i]));
    for(const l of ll)all.set(key(l),l);
    return ll;
  }
  for(let v=0;v<4;v++) {
    const alt=stars[v].reduce((s,e,i)=>s+(((flip>>e)&1)<<i),0);
    const admissible=models[0].roots.filter(r=>r.mask.length===(alt?2:1)&&(!alt||r.mask.includes(alt)));
    const fill=admissible[choice[v]%admissible.length];assert.ok(fill);
    const pos=stars[v].map(e=>1+2*e);
    add(fill.lines,[0,...pos,...pos.map(x=>x+1),...range(6).map(()=>next++)]);
  }
  let first;
  for(const [k,s] of (flip?[0,flip]:[0]).entries()) {
    const ll=models[0].ends[choice[k+4]], map=range(6).map(e=>1+2*e+((s>>e)&1));
    if(k) {
      const same=range(6).filter(e=>!((s>>e)&1));
      assert.ok(same.length===2||same.length===3);
      if(same.length===2) {
        const [a,b]=same, t=table(ll,13)[a][b];assert.ok(t>=6);
        map[t]=first.find(l=>l.includes(map[a])&&l.includes(map[b])).find(x=>x!==map[a]&&x!==map[b]);
      }
    }
    for(let p=6;p<13;p++)if(map[p]===undefined)map[p]=next++;
    const actual=add(ll,map);if(!k)first=actual;
  }
  return {n:next,faces,lines:[...all.values()],op:table([...all.values()],next)};
}
function embeds(h,lines,model) {
  const ll=lines.filter(l=>l.every(x=>h.includes(x))), score=x=>ll.filter(l=>l.includes(x)).length;
  const order=[...h].sort((a,b)=>score(b)-score(a)), map=new Map(), used=new Set();
  function go(i) {
    if(i===order.length)return true;
    const p=order[i], need=ll.filter(l=>l.includes(p)).map(l=>l.filter(x=>x!==p)).filter(l=>l.every(x=>map.has(x)));
    for(const q of points)if(!used.has(q)&&need.every(([a,b])=>model.op[map.get(a)][map.get(b)]===q)) {
      map.set(p,q);used.add(q);if(go(i+1))return true;used.delete(q);map.delete(p);
    }return false;
  }return go(0);
}
function analyze({n,faces,lines,op}) {
  const face=range(n).map(p=>faces.reduce((s,f,i)=>s+(f.has(p)?1<<i:0),0));
  const hist={},large=new Map();let count=0;
  for(let a=0;a<n;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++) {
    if(face[a]&face[b]&face[c])continue;count++;
    const m=[a,b,c], seen=new Uint8Array(n);seen[a]=seen[b]=seen[c]=1;
    for(let j=0;j<m.length;j++)for(let i=0;i<j;i++){
      const p=op[m[i]][m[j]];
      if(p>=0&&!seen[p]){seen[p]=1;m.push(p);}
    }
    if(m.length>13)throw Error('oversized hull');
    for(const f of faces) {
      const q=m.filter(x=>f.has(x));
      if(q.length>3 || (q.length===3&&op[q[0]][q[1]]!==q[2]))throw Error('prescribed plane recovered');
    }
    hist[m.length]=(hist[m.length]||0)+1;if(m.length>=4)large.set(key(m),m);
  }
  const owner=new Map(), max=[];
  for(const h of [...large.values()].sort((a,b)=>b.length-a.length)) {
    const tri=choose(h,3).filter(([a,b,c])=>op[a][b]!==c).map(key);
    const hits=new Set(tri.filter(q=>owner.has(q)).map(q=>owner.get(q)));
    if(hits.size) {
      if(hits.size!==1||!h.every(x=>max[[...hits][0]].includes(x)))throw Error('overlapping forced sections');
    }else {
      for(const t of tri)owner.set(t,max.length);max.push(h);
    }
  }
  for(const h of max)for(const m of models)assert.ok(embeds(h,lines,m));
  return {points:n,planes:faces.length,lines:lines.length,exteriorTriples:count,hullSizes:hist,
    maximalSections:max.length,largestExteriorHull:Math.max(...Object.keys(hist).map(Number))};
}
if(require.main===module) {
  const runs=[];
  for(const flip of [0,30,11]) {
    const choice=[0,0,0,0,0,0];
    const result=analyze(makeCone(flip,choice));
    runs.push({flip,choice,...result});
  }
  assert.deepEqual(runs.map(r=>[r.points,r.exteriorTriples,r.largestExteriorHull]),
    [[44,11824,6],[50,17899,7],[51,19123,7]]);
  console.log(JSON.stringify({rootAndExternalFillings:models.map(m=>[m.roots.length,m.ends.length]),runs},null,2));
}
module.exports={models,choose,range,edges,stars,table};
