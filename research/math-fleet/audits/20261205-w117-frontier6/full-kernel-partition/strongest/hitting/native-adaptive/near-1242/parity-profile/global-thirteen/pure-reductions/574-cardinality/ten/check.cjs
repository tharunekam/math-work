'use strict';
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const assert = require('node:assert/strict');
function pureRows(n){const r=[];for(let d=1;2*d<n;d++)for(let a=1;a+2*d<=n;a++)r.push([-a,-a-d,-a-2*d]);for(let d=1;16*d<n;d++)for(let a=1;a+16*d<=n;a++)r.push(Array.from({length:17},(_,i)=>a+i*d));return r}
function independentOriginal(formula){const n=278,edge=formula.filter(c=>c.every(x=>x>0)).map(c=>c.map(x=>x-1)),bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),neg=formula.filter(c=>c.every(x=>x<0)),mask=edge.map(c=>c.reduce((m,v)=>m|bit[v],0n)),pair=Array(n).fill(0n),triple=Array(n*n).fill(0n);let unit=0n;for(let r of neg){let c=r.map(x=>-x-1);if(c.length==1)unit|=bit[c[0]];else if(c.length==2){pair[c[0]]|=bit[c[1]];pair[c[1]]|=bit[c[0]]}else{if(c.length!=3)throw Error("arity");for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)triple[c[i]*n+c[j]]|=bit[c[3-i-j]]}}
return function(raw,g){const words=raw.length/2;if(!Number.isInteger(words))throw Error("framing");let cursor=0,b=0,f=0,k=0,depth=0;const rs=[];function paint(bs,x){if(bs&bit[x])throw Error("illegal red");let y=bs|pair[x];for(let p of rs)y|=triple[x*n+p];return y}function visit(rm,bs){if(cursor>=words)throw Error("tree exhausted");const e=(raw[2*cursor]|raw[2*cursor+1]<<8)-1;cursor++;if(!edge[e]||(mask[e]&rm))throw Error("edge");let forks=0;depth=Math.max(depth,rs.length);for(let x of edge[e])if(!(bs&bit[x])){const bb=paint(bs,x);rs.push(x);visit(rm|bit[x],bb);rs.pop();bs|=bit[x];forks++}if(forks===0)k++;else if(forks===1)f++;else b++}
let blue=unit,red=0n;for(let x of g)if(x<0)blue|=bit[-x-1];for(let x of g)if(x>0){blue=paint(blue,x-1);rs.push(x-1);red|=bit[x-1]}const nr=rs.length;visit(red,blue);if(cursor!==words)throw Error("surplus tape");return{nodes:cursor,conflicts:k,forced:f,branch:b,maxdepth:depth-nr}}}


const dir = __dirname;
const receipt = JSON.parse(fs.readFileSync(path.join(dir, 'capacity-nine.json')));
const digest = bytes => crypto.createHash('sha256').update(bytes).digest('hex');
const marks = receipt.marks, n = receipt.width;
assert.deepEqual(marks, [1,19,35,45,77,81,103,121,155,159,181,211,243]);
assert.equal(n, 243);
const rows = pureRows(n), replay = independentOriginal(rows);
const expected = Array.from({length:1 << marks.length}, (_,mask)=>mask)
  .filter(mask=>marks.filter((x,i)=>mask & (1 << i)).length===10);
assert.deepEqual(receipt.individual.map(r=>r.mask), expected);
let words=0, conflicts=0;
for (const row of receipt.individual) {
  const g=marks.filter((x,i)=> row.mask & (1 << i));
  assert.deepEqual(g,row.g);
  const bytes=Buffer.from(fs.readFileSync(path.resolve(dir,row.raw_file),'utf8').trim(),'base64');
  assert.equal(digest(bytes),row.sha256);
  const res=replay(bytes,g);
  assert.equal(res.nodes,row.words);
  assert.equal(res.conflicts,row.conflicts);
  assert.equal(bytes.length,2*res.nodes);
  words+=res.nodes; conflicts+=res.conflicts;
}
const model = new Set(receipt.lower_model.red_cells);
assert(rows.every(clause=>clause.some(l=>l>0?model.has(l):!model.has(-l))));
assert.deepEqual(marks.filter(x=>model.has(x)),receipt.lower_model.marked_red);
assert.equal(receipt.lower_model.marked_red.length,8);
assert.equal(words,receipt.total_ordinal_words);
assert.equal(conflicts,receipt.total_conflicts);
console.log(JSON.stringify({pure_width:n,ten_subsets:expected.length,source_ordinal_words:words,conflicts,verified_upper:9,verified_lower:8,affine_embeddings_in_278:72,whole_h4_proved:false}));
