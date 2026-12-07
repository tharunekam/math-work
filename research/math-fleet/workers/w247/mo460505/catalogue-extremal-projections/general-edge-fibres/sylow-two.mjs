import assert from 'node:assert/strict';
import {frameAlgebra,centralPartitions} from './projected-order-three.mjs';
const verts=[0,1,2,3,4,5],perm=q=>q.length?q.flatMap(x=>perm(q.filter(y=>x!==y)).map(p=>[x,...p])):[[]], S=perm(verts),A=frameAlgebra(S);
const tag=H=>H.join('/'),syl=A.group(['123045','032145','012354'].map(x=>A.index.get(x))),G=new Map;
const Q=[{H:[A.id],gen:[]}];for(const cur of Q){for(const j of syl){if(cur.H.includes(j))continue;const gens=cur.gen.concat(j),K=A.group(gens),t=tag(K);if(!G.has(t)){G.set(t,true);Q.push({H:K,gen:gens});}}}const seen=new Set,cls=[];
for(const cur of Q){if(cur.H.length<4||seen.has(tag(cur.H)))continue;for(let k=0;k<720;k++)seen.add(tag(cur.H.map(j=>A.mul[A.mul[A.inv[k]][j]][k]).sort((a,b)=>a-b)));cls.push(cur);}

assert.equal(syl.length,16);
const classes=cls.map(c=>{const r=centralPartitions(S,c.H);return {size:c.H.length,gen:c.gen.map(i=>S[i].join('')),domains:r.domains,count:r.count,pass:r.rows.length};});
assert.deepEqual([4,8,16].map(n=>classes.filter(c=>c.size===n).length),[7,7,1]);
assert.deepEqual(classes.filter(c=>c.pass).map(c=>[c.gen,c.count,c.pass]),[[['123045'],2016,12],[['123054'],756,8]]);
console.log(JSON.stringify(classes));
