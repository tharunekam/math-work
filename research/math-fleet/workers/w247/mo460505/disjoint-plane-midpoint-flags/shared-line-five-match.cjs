'use strict';
const assert=require('node:assert/strict');
const {models,range,choose}=require('./pasch-cone-fillings.cjs');
const {all,mappings}=require('./shared-line-perspectivities.cjs');
function construct(A,B,f,m,range,choose) {
  let next=13;
  const Af=range(13),Bf=range(13).map(i=>{const v=f.indexOf(i);return v<0?next++:v;});
  const pt=(d,s)=>1+2*d+s, ray=i=>(i-1)>>1;
  const Apts=Af.map(d=>pt(d,0)),Bpts=Bf.map((d,y)=>pt(d,d<13&&y>=3?1:0));
  const P=A.lines.map(l=>l.map(y=>Apts[y])),Q=B.lines.map(l=>l.map(y=>Bpts[y]));
  let blocks=[];
  for(const line of [...P,...Q]) {
    let b={D:new Set(line.map(ray)),req:[line]};let i;
    while((i=blocks.findIndex(q=>[...q.D].filter(s=>b.D.has(s)).length>=2))>=0){
      const v=blocks.splice(i,1)[0];for(const d of v.D)b.D.add(d);b.req.push(...v.req);
    }
    blocks.push(b);
  }
  const id=(a,b)=>Math.min(a,b)*66+Math.max(a,b),used=new Set();
  for(const b of blocks){for(const [x,y] of choose([...b.D],2)){if(used.has(id(x,y)))throw Error('repeated pair');used.add(id(x,y));}}
  const remaining=range(66).filter(x=>x>=next);
  let state=148381;
  function rand(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state/4294967296;}
  for(const b of blocks){
    let pos=[...b.D];
    while(pos.length<6){
      const options=remaining.filter(x=>!pos.includes(x)&&pos.every(y=>!used.has(id(x,y))));
      if(!options.length)throw Error('no filler');
      const x=options[Math.floor(rand()*options.length)];
      for(const y of pos)used.add(id(x,y));pos.push(x);
    }
    b.ds=pos;
  }
  const R=m.lines.filter(l=>l.includes(0)).map(l=>l.filter(y=>y!==0)),rowOf=p=>R.findIndex(l=>l.includes(p)),es=range(6);
  const perms=a=>a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>j!==i)).map(l=>[x,...l])):[[]];
  const p6=perms(es),rootLines=m.lines.filter(l=>!l.includes(0));
  for(const b of blocks){
    const ds=b.ds,req=new Set(b.req.map(l=>l.slice().sort((a,b)=>a-b).join(',')));
    let solution=null;
    for(const perm of p6){for(let flip=0;flip<64;flip++){
      const map=(p)=>p===0?0:pt(ds[perm[rowOf(p)]],R[rowOf(p)].indexOf(p)^((flip>>rowOf(p))&1));
      const lines=m.lines.map(l=>l.map(map));
      const set=new Set(lines.map(l=>l.slice().sort((a,b)=>a-b).join(',')));
      if([...req].every(v=>set.has(v))){solution=lines;b.permutation=perm;b.flips=flip;break;}
    }if(solution)break;}
    if(!solution)return {failed:[...req],ds};
    b.lines=solution;
  }
  const planes=[P,Q,...blocks.map(b=>b.lines)],allLines=new Map(),selected=new Map(),sets=planes.map(ls=>new Set(ls.flat()));
  for(const ls of planes)for(const l of ls){const ll=l.slice().sort((a,b)=>a-b);allLines.set(ll.join(','),ll);
    for(const [x,y] of choose(ll,2)){const k=x*133+y,r=ll.find(t=>t!==x&&t!==y);if(selected.has(k)&&selected.get(k)!==r)throw Error('incompatible products');selected.set(k,r);}}
  for(const [i,j] of choose(range(sets.length),2)){const inter=[...sets[i]].filter(x=>sets[j].has(x)).sort((a,b)=>a-b);
    if(inter.length>1&&!(inter.length===3&&allLines.has(inter.join(','))))throw Error('excess overlap');}
  const products=Array.from({length:133},()=>new Int16Array(133).fill(-1));
  for(const l of allLines.values())for(const [u,v] of choose(l,2))products[u][v]=products[v][u]=l.find(w=>w!==u&&w!==v);
  let oversized=null;for(let a=0;a<133&&!oversized;a++)for(let b=0;b<a&&!oversized;b++)for(let c=0;c<b&&!oversized;c++){
    if(sets.some(s=>s.has(a)&&s.has(b)&&s.has(c))||products[a][b]===c)continue;
    const hh=[a,b,c],v=new Uint8Array(133);v[a]=v[b]=v[c]=1;
    for(let j=0;j<hh.length&&hh.length<14;j++)for(let i=0;i<j&&hh.length<14;i++){
      const x=products[hh[i]][hh[j]];if(x>=0&&!v[x]){hh.push(x);v[x]=1;}
    }
    if(hh.length>13)oversized={seed:[a,b,c],firstFourteen:hh};
  }
  return {points:133,fourteenPointSeed:oversized,usedPoints:new Set(planes.flat(2)).size,exteriorPlanes:2,rootPlanes:blocks.length,
    physicalLines:allLines.size,pairCoverage:selected.size,commonRayCount:Af.filter(x=>Bf.includes(x)).length,
    commonPhysicalLine:Apts.filter(x=>Bpts.includes(x)),directions:[Af,Bf],rootParameters:blocks.map(b=>[b.ds,b.permutation,b.flips])};
}
const A=all[0][0],B=all[0][0],f=mappings(A,B,5).examples[0];
function pencilAudit(A,B,C,z,f){
const op=Array.from({length:54},()=>new Int16Array(54).fill(-1)),owner=Array(54).fill(0),rows=[];
const maps=[[0,1,2,...Array.from({length:10},(_,i)=>3+i)],[0,1,2,...Array.from({length:10},(_,i)=>13+i)],[0,1,2,...Array.from({length:10},(_,i)=>23+i)]];let n=33;
const add=(a,b,c)=>{for(const [i,j,k] of [[a,b,c],[a,c,b],[b,c,a]]){
if(op[i][j]>=0&&op[i][j]!==k)throw Error('pair');op[i][j]=op[j][i]=k;}rows.push([a,b,c]);};
for(let i=0;i<3;i++){const mm=[A,B,C][i];for(const p of maps[i])owner[p]|=(1<<i);for(const l of mm.lines)add(...l.map(x=>maps[i][x]));}
const root=maps[2][z];for(let i=3;i<13;i++){const x=maps[0][i];if(f[i]!==-1)add(root,x,maps[1][f[i]]);else add(root,x,n++);}
for(let y=3;y<13;y++)if(!f.includes(y))add(root,maps[1][y],n++);
let largest=0;
for(let x=0;x<n;x++)for(let y=0;y<x;y++)for(let w=0;w<y;w++){
if(owner[x]&owner[y]&owner[w]||op[x][y]===w)continue;
const H=[x,y,w],v=new Uint8Array(n);v[x]=v[y]=v[w]=1;
for(let j=0;j<H.length;j++)for(let i=0;i<j;i++){const p=op[H[i]][H[j]];if(p>=0&&!v[p]){H.push(p);v[p]=1;}}
if(H.length>13||[1,2,4].some(bit=>{let a=H.filter(y=>owner[y]&bit);return a.length>3||a.length===3&&op[a[0]][a[1]]!==a[2];}))return {seed:[x,y,w],size:H.length};
largest=Math.max(largest,H.length);}
return {passes:true,largest};}
const threePlaneHulls={}; let fiveMaps=0;
for(let i=0;i<4;i++)for(let j=0;j<=i;j++){
  const first=all[0][i], second=all[0][j], scores=mappings(first,second,5).zeroMaps;
  fiveMaps+=scores.length;
  for(const map of scores)for(const third of all[0])for(let z=3;z<13;z++){
    const test=pencilAudit(first,second,third,z,map);assert.ok(test.passes);
    threePlaneHulls[test.largest]=(threePlaneHulls[test.largest]||0)+1;
  }
}
assert.equal(fiveMaps,150);assert.deepEqual(threePlaneHulls,{9:6000});
const out=construct(A,B,f,models[0],range,choose);
assert.ok(!out.failed);
assert.equal(out.rootPlanes,36);assert.equal(out.commonRayCount,8);
console.log(JSON.stringify({matching:f,threePlaneHulls,...out},null,2));
