import fs from 'node:fs';
import assert from 'node:assert/strict';

function localEmbeddingScan(lines,models,limit=1){
 const third=new Int16Array(133*133).fill(-1),lineID=new Int16Array(133*133).fill(-1);
 for(let k=0;k<lines.length;k++){const r=lines[k];for(let i=0;i<3;i++){let a=r[i],b=r[(i+1)%3],c=r[(i+2)%3];third[133*a+b]=third[133*b+a]=c;lineID[133*a+b]=lineID[133*b+a]=k;}}
 const targets=Object.values(models).map(L=>{const t=new Int8Array(169).fill(-1);for(let r of L)for(let i=0;i<3;i++){let a=r[i],b=r[(i+1)%3],c=r[(i+2)%3];t[13*a+b]=t[13*b+a]=c;}return t;});
 const stamp=new Uint32Array(133),pos=new Uint8Array(133);let no=0;
 const seen=new Set(),patterns=new Map(),negative=[],counts=Array(15).fill(0),distinct=Array(15).fill(0);
 function embeds(steps,all){
  for(let tab of targets)for(let a=0;a<13;a++)for(let b=0;b<13;b++)if(a!==b)for(let c=0;c<13;c++)if(c!==a&&c!==b&&c!==tab[13*a+b]){
    const img=[a,b,c];let used=(1<<a)|(1<<b)|(1<<c),ok=true;
    for(let [i,j] of steps){let v=tab[13*img[i]+img[j]];if(used&(1<<v)){ok=false;break;}used|=1<<v;img.push(v);}
    if(!ok)continue;for(let [i,j,k] of all)if(tab[13*img[i]+img[j]]!==img[k]){ok=false;break;}if(ok)return true;
  }return false;
 }
 for(let x=0;x<133;x++)for(let y=x+1;y<133;y++)for(let z=y+1;z<133;z++){
  no++;let q=[x,y,z],steps=[];for(let i=0;i<3;i++){stamp[q[i]]=no;pos[q[i]]=i;}
  for(let j=1;j<q.length&&q.length<14;j++)for(let i=0;i<j&&q.length<14;i++){let v=third[133*q[i]+q[j]];if(v>=0&&stamp[v]!==no){stamp[v]=no;pos[v]=q.length;q.push(v);steps.push([i,j]);}}
  counts[q.length]++;if(q.length<=3)continue;if(q.length>13)return {status:'overflow',seed:[x,y,z]};
  const key=q.slice().sort((a,b)=>a-b).join(',');if(seen.has(key))continue;seen.add(key);distinct[q.length]++;
  const all=[],indices=[];for(let j=1;j<q.length;j++)for(let i=0;i<j;i++){
   let pair=133*q[i]+q[j],k=third[pair];if(k<0||pos[k]<=j)continue;all.push([i,j,pos[k]]);indices.push(lineID[pair]);
  }
  const type=all.map(t=>t.join(',')).join(';');let possible=patterns.get(type);if(possible===undefined){possible=embeds(steps,all);patterns.set(type,possible);}
  if(!possible){negative.push({seed:[x,y,z],points:q,indices,steps:steps.map(([a,b],j)=>[q[a],q[b],q[3+j]])});if(negative.length>=limit)return {status:'obstructed',negative,patterns:patterns.size};}
 }
 return {status:negative.length?'obstructed':'clean',negative,counts,distinct,patterns:patterns.size};
}

function ambientExtensionCheck(lines){
 const adj=Array.from({length:133},()=>new Uint8Array(133)),third=new Int16Array(133*133).fill(-1),dirAdj=Array.from({length:67},()=>new Uint8Array(67));
 for(const r of lines)for(let j=0;j<3;j++){let a=r[j],b=r[(j+1)%3],c=r[(j+2)%3];adj[a][b]=adj[b][a]=1;third[133*a+b]=third[133*b+a]=c;
 if(a&&b){let u=(a+1)>>1,v=(b+1)>>1;if(u!==v)dirAdj[u][v]=dirAdj[v][u]=1;}}
 function palette(graph){
  const order=Array.from({length:graph.length-1},(_,i)=>i+1).sort((a,b)=>graph[a].reduce((x,y)=>x+y,0)-graph[b].reduce((x,y)=>x+y,0));
  const independent=[];for(let x of order)if(independent.every(y=>!graph[x][y]))independent.push(x);
  return independent;
 }
 const paletteP=palette(adj),paletteD=palette(dirAdj);
 function reserve(U,rooted){
  const graph=rooted?dirAdj:adj,P=rooted?paletteD:paletteP,X=rooted?[...new Set(U.filter(x=>x>0).map(x=>(x+1)>>1))]:U;
  const need=rooted?6-X.length:13-X.length;
  const available=P.filter(z=>!X.includes(z)&&X.every(w=>!graph[z][w]));
  return available.length>=need?available.slice(0,need):null;
 }
 const counts=Array(15).fill(0),noncollinear=Array(15).fill(0),fail=[],stamp=new Uint32Array(133);let clock=0,checked=0,actualLineSeeds=0;
 const goodSets=new Set();
 for(let a=0;a<133;a++)for(let b=a+1;b<133;b++)for(let c=b+1;c<133;c++){
  clock++;let q=[a,b,c];for(let x of q)stamp[x]=clock;
  for(let j=1;j<q.length&&q.length<14;j++)for(let i=0;i<j&&q.length<14;i++){let x=third[133*q[i]+q[j]];if(x>=0&&stamp[x]!==clock){stamp[x]=clock;q.push(x);}}
  counts[q.length]++;if(q.length>13)return {ok:false,overflow:[a,b,c]};
  if(third[133*a+b]===c){actualLineSeeds++;continue;}noncollinear[q.length]++;
  const key=q.length>3?q.slice().sort((x,y)=>x-y).join(','):null;if(key&&goodSets.has(key))continue;
  const rooted=q.includes(0),reservePts=reserve(q,rooted);if(!reservePts){fail.push({q,rooted});if(fail.length>2)return {ok:false,fail};continue;}
  if(key)goodSets.add(key);checked++;
 }
 return {ok:!fail.length,fail,counts,noncollinear,checked,knownLines:actualLineSeeds,pointReserve:paletteP,directionReserve:paletteD};
}

const read=(p)=>fs.readFileSync(new URL(p,import.meta.url),'utf8');
const modes={base:['',406,9],extended:['extended/',478,13],collective:['../three-triangle-obstruction/',406,9]};
const spec=modes[process.argv[2]??'base'];assert(spec);
const [folder,expectedLines,expectedRooted]=spec;
const A=read(folder+'ambient-lines.txt').trim().split(/\n/).map(s=>s.trim().split(/\s+/).map(Number));
const P=JSON.parse(read(folder+'planes.json'));
const models=Object.fromEntries(Object.entries(JSON.parse(read('../fifteen-line-decoding/systems.json'))).map(([k,v])=>[k,v.lines]));
const lineKey=r=>r.slice().sort((a,b)=>a-b).join(',');
const lineSet=new Set(A.map(lineKey)),used=new Set();
assert.equal(P.points,133);assert.equal(P.root,0);assert.equal(A.length,expectedLines);assert.equal(lineSet.size,A.length);
for(const r of A){assert.equal(r.length,3);assert.equal(new Set(r).size,3);assert(r.every(x=>Number.isInteger(x)&&x>=0&&x<133));for(let j=1;j<3;j++)for(let i=0;i<j;i++){const k=lineKey([r[i],r[j]]);assert(!used.has(k));used.add(k);}}
assert.equal(used.size,3*expectedLines);
for(let i=1;i<=66;i++)assert(lineSet.has(lineKey([0,2*i-1,2*i])));
assert.equal(P.rooted.length,expectedRooted);assert.equal(P.external.length,8);
const prescribed=[...P.rooted,...P.external];assert.equal(new Set(prescribed.map(lineKey)).size,expectedRooted+8);
for(const S of prescribed){assert.equal(S.length,13);assert.equal(new Set(S).size,13);const rs=A.filter(r=>r.every(x=>S.includes(x)));assert.equal(rs.length,26);}
for(let i=0;i<P.external.length;i++){const E=P.external[i]; assert(!E.includes(0));for(let j=0;j<3;j++)assert(E.includes(2*j+1+((i>>(2-j))&1)));}
const checked=localEmbeddingScan(A,models);assert.equal(checked.status,'clean');
const ext=ambientExtensionCheck(A);assert.equal(ext.ok,true);assert.deepEqual(ext.counts,checked.counts);
assert.equal(ext.counts.reduce((a,b)=>a+b,0),383306);assert.equal(ext.counts[14],0);assert.equal(ext.counts[13],(expectedRooted+8)*260);assert.equal(checked.distinct[13],expectedRooted+8);assert.equal(ext.knownLines,expectedLines);
console.log(JSON.stringify({lines:A.length,coveredPairs:used.size,closedPlanes:prescribed.length,allTriples:383306,alreadyLines:ext.knownLines,separatelyCompletableTriples:383306-ext.knownLines,closureCounts:ext.counts,distinctHullsSizeFourThroughThirteen:checked.distinct.slice(4,14),abstractPatternCount:checked.patterns,pointReserve:ext.pointReserve,directionReserve:ext.directionReserve},null,2));
