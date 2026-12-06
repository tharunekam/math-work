import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';

function minimalCold(K,suffixes){const S=2**K,mask=S-1,far=S/2,marks=new Uint32Array(S);let generation=0,visits=0;function tick(rows,c){generation++;visits+=rows.length;const ys=[];for(const x of rows){const y=(((x<<1)|c)^(x|(x>>>1)))&mask;if(marks[y]!==generation){ys.push(y);marks[y]=generation}if(!(x&far)){const z=y^far;if(marks[z]!==generation){ys.push(z);marks[z]=generation}}}return ys}let base=[Array.from({length:S},(_,i)=>i)];for(let t=1;t<200;t++){let v=tick(base.at(-1),1);if(v.length===base.at(-1).length)break;base.push(v)}function sample(d,gaps){let rows=base[d];for(const g of gaps){rows=tick(rows,0);for(let i=0;i<g;i++)rows=tick(rows,1)}const b=rows[0]&1;return rows.every(x=>(x&1)===b)?b:-1}let uncertified=[],proved=[];for(const g of suffixes){let hi=base.length-1,lo=-1;const val=sample(hi,g);if(val<0){uncertified.push(g);continue}while(hi-lo>1){const mid=(lo+hi)>>1;if(sample(mid,g)<0)lo=mid;else hi=mid}proved.push({g,d:hi,b:val})}return{K,stable:base.length-1,visits,uncertified,proved}}

const expected=JSON.parse(await readFile(new URL('minimal-gap-thresholds.json',import.meta.url),'utf8'));
const extend=rows=>rows.flatMap(r=>Array.from({length:r.d},(_,d)=>[d,...r.g]));
const first=minimalCold(14,Array.from({length:9},(_,c)=>[c]));
assert.deepEqual(first.proved,expected.two);
const second=minimalCold(14,extend(first.proved));
assert.deepEqual(second.proved,expected.three);
const third=minimalCold(14,extend(second.proved));
const last=minimalCold(16,third.uncertified);
assert.equal(last.uncertified.length,0);
assert.deepEqual([...third.proved.map(q=>[14,...q.g,q.d,q.b]),...last.proved.map(q=>[16,...q.g,q.d,q.b])],expected.four);
console.log(JSON.stringify({two:extend(first.proved).length,three:extend(second.proved).length,four:extend(third.proved.concat(last.proved)).length}));
