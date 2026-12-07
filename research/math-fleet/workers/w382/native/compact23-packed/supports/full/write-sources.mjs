import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {maximumExtensions} from './extensions.mjs';
import {intervalMaxCover} from './physical-cover.mjs';
import {generateFullCover} from './generate.mjs';
const read=name=>readFileSync(new URL(name,import.meta.url),'utf8');
const hash=s=>createHash('sha256').update(s).digest('hex');
const global=JSON.parse(read('global.json')),left=JSON.parse(read('left.json'));
const right=JSON.parse(read('../sixteen/classification.json'));
assert.deepEqual(maximumExtensions(global.seed,90),global);
assert.deepEqual(maximumExtensions(global.seed,45),left);
const cover=JSON.parse(read('cover.json'));
assert.deepEqual(intervalMaxCover(90,global.seed,38,global.words),cover);
const all=[];
for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++){
  const row=[a,a+d,a+2*d,a+3*d];all.push(row);
}
const b=i=>1n<<BigInt(i);
const clean=w=>all.every(row=>row.some(i=>(w&b(i))===0n));
const ok=[];
for(const u of left.words)for(const v of right.words){
  const w=BigInt(u)|(BigInt(v)<<45n);if(clean(w))ok.push(String(w));
}
ok.sort((a,c)=>BigInt(a)<BigInt(c)?-1:BigInt(a)>BigInt(c)?1:0);
assert.deepEqual(ok,global.words);
const seen=new Set();let splits=0,caps=0,hits=0;
function replay(t,on,off) {
  if(t.hit!==undefined){const w=BigInt(global.words[t.hit]);assert.equal(w&on,w);seen.add(t.hit);hits++;return;}
  if(t.site!==undefined){const bit=b(t.site);assert.ok(t.site>=0&&t.site<90&&!((on|off)&bit));
    splits++;replay(t.no,on,off|bit);replay(t.yes,on|bit,off);return;}
  caps++;const pool=BigInt(t.pool);let used=0n;
  for(let j=0;j<90;j++)if(!((off|pool)&b(j)))assert.equal(clean(on|b(j)),false);
  for(const sites of t.groups){
    const mask=sites.reduce((w,j)=>w|b(j),0n);
    assert.ok(!(mask&~pool)&&!(mask&used)&&!clean(on|mask));used|=mask;
  }
  assert.ok(pool.toString(2).replace(/0/g,'').length<=37+t.groups.length);
}
replay(cover.tree,BigInt(global.seed),0n);
assert.deepEqual([seen.size,hits,caps,splits],[14,14,2300,2313]);
const generated=generateFullCover(cover);
const records=Object.entries(generated.modules).map(([module,source])=>{
  writeFileSync(join(process.argv[2],module+'.lean'),source);
  return {module,sha256:hash(source),bytes:Buffer.byteLength(source)};
});
assert.deepEqual(records,JSON.parse(read('sources.json')));
console.log(JSON.stringify({replay:{rows:all.length,hits,splits,caps,words:global.words.length},batches:generated.batches.length,
  left_optimum:left.optimum,right_optimum:right.wanted,total_optimum:global.optimum,pairs:left.words.length*right.words.length}));
