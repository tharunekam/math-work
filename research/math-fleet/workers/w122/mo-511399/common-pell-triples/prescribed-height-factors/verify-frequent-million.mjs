import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {anyThreeCensus} from './kernel-box.mjs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const read=async p=>readFile(new URL(p,import.meta.url),'utf8');
const r=JSON.parse(await read('./frequent-million.json')),fibers=JSON.parse(await read('./frequent-complete.json'));
const src=await read('../../common-mark-search/common_marks.cpp');
assert.deepEqual(r.heights,src.match(/heights=\{([^}]+)\}/)[1].split(',').map(Number));
const mode=process.argv[2]||'summary';
if(mode==='box')assert.deepEqual(anyThreeCensus(r.heights,1000000,5000),r);
if(mode==='fibers')for(const f of fibers)assert.deepEqual(genericCover(f.abc),f);
assert.ok(['summary','box','fibers'].includes(mode));
const gcd=(a,b)=>b?gcd(b,a%b):a;
const archived=(await read('../../common-mark-search/common-mark-hits.txt')).trim().split(/\r?\n/).map(line=>line.split(' ').slice(0,3).join(','));
archived.push(...JSON.parse(await read('../../common-mark-search/wide-pell.json')).map(z=>z.abc.join(',')));
const prior=new Set(archived),keys=new Set(r.triples.map(row=>row.abc.join(',')));
assert.equal(prior.size,94);assert.equal(keys.size,98);assert.ok([...prior].every(k=>keys.has(k)));
const primitive=new Map(fibers.map(f=>[f.abc.join(','),f]));assert.equal(primitive.size,92);
const counts={},pc={},all=new Set();
for(const f of fibers){const n=f.marks.length;pc[n]=(pc[n]||0)+1;}
for(const row of r.triples){
 const g=row.abc.reduce(gcd),k=row.abc.map(v=>v/g).join(','),f=primitive.get(k);
 all.add(k);assert.ok(f);
 for(const [sx,sy]of row.marks){const x=BigInt(sx),y=BigInt(sy);assert.equal(row.abc.reduce((n,a)=>n*(1n+BigInt(a)*x),1n),y*y);}
 const n=f.marks.filter(([x])=>BigInt(x)%BigInt(g)===0n).length;counts[n]=(counts[n]||0)+1;
}
assert.equal(all.size,92);assert.deepEqual(counts,{3:65,4:28,5:5});assert.deepEqual(pc,{3:59,4:28,5:5});
assert.equal(fibers.reduce((a,v)=>a+v.classes.length,0),617);
console.log(JSON.stringify({coefficients:keys.size,primitive:primitive.size,counts,pc}));
