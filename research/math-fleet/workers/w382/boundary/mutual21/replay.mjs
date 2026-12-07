import assert from 'node:assert/strict';
import {readFileSync,readdirSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
const original=read('../crossing-residuals21.tsv');
assert.equal(createHash('sha256').update(original).digest('hex'),'881b2d36935980e53d4a015059e9dc40f62dce56042ee558a091d43b5ca34e7a');
function setSystem(raw){
 const rows=raw.trim().split(/\r?\n/).map(l=>l.trim().split(/\s+/).map(Number));
 const points=[],candidates=[];
 for(let d=1;3*d<90;d++)for(let a=0;a<45&&a+3*d<90;a++)if(a+d<45&&a+2*d>=45){candidates.push([a,d]);points.push([0,1,2,3].reduce((x,k)=>x|1n<<BigInt(a+k*d),0n))}
 const flip=w=>{let r=0n;for(let i=0;i<45;i++){r=2n*r+(w&1n);w>>=1n}return r};
 const choices=rows.map(([l,r])=>{const W=BigInt(l)|(flip(BigInt(r))<<45n),ids=[];for(let i=0;i<points.length;i++)if((points[i]&W)===points[i])ids.push(i);return ids});
 return {rows,candidates,choices}
}

const {rows,candidates,choices}=setSystem(original);
const sources=readdirSync(fileURLToPath(new URL('.',import.meta.url))).filter(x=>/^Mutual21Page\d+\.lean$/.test(x)).sort();
const embedded=sources.flatMap(name=>[...read(name).matchAll(/⟨(\d+),(\d+),(\d+)⟩/g)].map(m=>m.slice(1).map(Number)));
assert.deepEqual(embedded,rows.map(([l,r],i)=>[l,r,choices[i].length]));
const historical=JSON.parse(read('../matrix/central-compatibility/mutual-cover-21.json'));
const ids=historical.covers.map(t=>candidates.findIndex(([a,d])=>a===t.start&&d===t.step));
const covered=new Array(ids.length).fill(0);
for(const list of choices){const idx=ids.findIndex(k=>list.includes(k));assert.ok(idx>=0);covered[idx]++}
assert.deepEqual(covered,historical.covers.map(t=>t.first_covered));
const bins=Array.from({length:27},(_,k)=>choices.filter(xs=>xs.length===k).length);
assert.deepEqual(bins,[0,0,0,0,1,4,13,41,82,177,243,448,552,612,580,506,374,307,236,130,77,28,14,4,2,0,2]);
console.log(JSON.stringify({source_rows:rows.length,pages:sources.length,crossing_progressions:candidates.length,multiplicities:bins}));
