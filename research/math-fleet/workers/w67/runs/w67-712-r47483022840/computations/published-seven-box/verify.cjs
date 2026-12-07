'use strict';
const fs=require('node:fs'),crypto=require('node:crypto'),assert=require('node:assert/strict');
const {census,perm,inducedmap,restrict,bits}=require('./box.cjs');
const {parseExact,scorer,controls}=require('./price.cjs');
const {independentCensus,aggregate}=require('./margin.cjs');
const raw=fs.readFileSync(process.argv[2]),hash=crypto.createHash('sha256').update(raw).digest('hex');
assert.equal(hash,'36f31cb3e30fa353c83a4a23b20cfed5846594d9983cd4f881ec7cf4cdc18625');
const cert=parseExact(raw.toString('utf8')),price=scorer(cert),controlsPassed=controls(cert,price);
const c=census(),physical=new Set(independentCensus()),seen=new Set();
const A=[0,1,2],B=[3,4],C=[5,6],group=[];
for(const a of perm(A))for(const b of perm(B))for(const d of perm(C))for(const flip of [false,true])
  group.push(inducedmap(7,[...a,...(flip?d:b),...(flip?b:d)]));
const relabel=inducedmap(7,[3,0,6,2,5,1,4]);
const rows=c.reps.map(({mask,orbit})=>{
  const graph=bits(mask,7),members=new Set(group.map(p=>restrict(graph,p)));
  assert.equal(members.size,orbit);
  for(const m of members){assert(physical.has(m));assert(!seen.has(m));seen.add(m)}
  const score=price(mask).total;
  assert.equal(price(restrict(graph,relabel)).total,score);
  return [mask,orbit,String(score)];
});
assert.equal(seen.size,physical.size);assert.deepEqual(rows,JSON.parse(fs.readFileSync(__dirname+'/prices.json')));
const result=aggregate(cert,rows);assert.deepEqual(result,JSON.parse(fs.readFileSync(__dirname+'/margin.json')));
console.log(JSON.stringify({input_sha256:hash,published_regressions:controlsPassed,physical:seen.size,marked:rows.length,
  relabels_checked:rows.length,coefficient:result.box_coefficient,positive_root:result.algebraic_root}));
