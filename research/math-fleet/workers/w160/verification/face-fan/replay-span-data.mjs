import fs from 'node:fs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
const [p,f,s]=process.argv.slice(2);if(!s)throw Error('node replay-span-data.mjs polytope.json certificate.json span-data.json');
const P=JSON.parse(fs.readFileSync(p)),F=JSON.parse(fs.readFileSync(f)),bytes=fs.readFileSync(s),S=JSON.parse(bytes);
const V=P.vertices, nodes=new Map(S.nodes.map(n=>[n.face,n])), faces=new Map(F.nodes.map(n=>[n.face,n]));
assert.equal(nodes.size,faces.size);assert.equal(S.root,F.root);
let cs=0;
function verify(v,ids,rep){const [d,c]=rep;assert(Number.isSafeInteger(d)&&d>0&&ids.length===c.length&&c.every(Number.isSafeInteger));for(let k=0;k<10;k++)assert.equal(c.reduce((u,a,j)=>u+BigInt(a)*BigInt(V[ids[j]][k]),0n),BigInt(d)*BigInt(v[k]));cs++;}
S.top.forEach((v,j)=>verify(Array.from({length:10},(_,i)=>Number(i===j)),nodes.get(S.root).basis,v));assert.equal(S.top.length,10);
for(const [key,n]of nodes){const f=faces.get(key);assert(n.basis.every(i=>f.vertices.includes(i)));if(n.children){verify(V[f.apex],n.basis,n.apexCoords);assert.equal(n.children.length,f.children.length);for(const [j,[r,ch,rs]]of n.children.entries()){assert.deepEqual([r,ch],f.children[j]);assert.equal(rs.length,n.basis.length);rs.forEach((v,i)=>verify(V[n.basis[i]],[f.apex,...nodes.get(ch).basis],v));}}else assert.deepEqual(f.vertices,n.basis);}
console.log(JSON.stringify({verified:true,decompositions:cs,scalarIdentities:10*cs,sha256:createHash('sha256').update(bytes).digest('hex')}));
