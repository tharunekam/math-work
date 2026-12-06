import fs from 'node:fs';
import assert from 'node:assert/strict';
const here=new URL('.',import.meta.url);
const read=name=>fs.readFileSync(new URL(name,here),'utf8');
const inputs=JSON.parse(read('catalogues.json'));
function fullCensus(lines){const n=133,t=Array.from({length:n},(_,x)=>Int16Array.from({length:n},(_,y)=>x===y?x:-1));for(const row of lines){if(!Array.isArray(row)||row.length!==3||new Set(row).size!==3||row.some(x=>!Number.isInteger(x)||x<0||x>=n))throw Error('bad line');for(let i=0;i<3;i++)for(let j=0;j<i;j++){const a=row[i],b=row[j];if(t[a][b]!==-1)throw Error('repeated pair');t[a][b]=t[b][a]=row[3-i-j];}}if(lines.length!==2926||t.some(row=>row.includes(-1)))throw Error('incomplete');const pts=new Uint8Array(67),seen=new Uint32Array(n),counts={},planes=new Set;let tag=0;for(let a=0;a<n;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){tag++;pts[0]=a;pts[1]=b;pts[2]=c;seen[a]=seen[b]=seen[c]=tag;let size=3;hull:for(let i=0;i<size;i++)for(let j=0;j<i;j++){const v=t[pts[i]][pts[j]];if(seen[v]!==tag){seen[v]=tag;pts[size++]=v;if(size===67){size=133;break hull;}}}counts[size]=(counts[size]||0)+1;if(size===13)planes.add([...pts.slice(0,13)].sort((x,y)=>x-y).join(','));}if(tag!==383306)throw Error('triple census');return{tested:tag,generatorHullSizes:counts,planeCount:planes.size,rooted:[...planes].filter(s=>s.startsWith('0,')).length,planePointSets:[...planes].sort().map(s=>s.split(',').map(Number))};}
for (const p of inputs) {
 const lines=read(`lines-${p.catalogueNumber}.txt`).trim().split(/\r?\n/).map(row=>row.split(/\s+/).map(Number));
 const actual=fullCensus(lines), receipt=JSON.parse(read(`census-${p.catalogueNumber}.json`));
 assert.deepEqual(actual,receipt);
 const key=row=>row.slice().sort((a,b)=>a-b).join(',');
 const known=new Set(actual.planePointSets.map(key));
 const retained=p.cat.filter(b=>known.has(key([0,...b.flatMap(d=>[2*d-1,2*d])])));
 const outer=[0,1].map(s=>p.section.map(d=>2*d-1+s));
 assert.equal(retained.length,135);assert.equal(actual.rooted,135);assert.equal(actual.planeCount,137);
 assert.ok(outer.every(q=>known.has(key(q))));
 console.log(JSON.stringify({catalogue:p.catalogueNumber,triples:actual.tested,hulls:actual.generatorHullSizes,catalogueRootPlanes:retained.length,exterior:outer}));
}
