'use strict';
const {range,choose,tr}=require('./box.cjs');
const {census}=require('./dense.cjs');
const {parseExact,scorer:literal,controls}=require('./price.cjs');
const {scorer:fast}=require('./fast-price.cjs');
const centers=choose(range(7),2).map(C=>tr[7].reduce((m,t,i)=>C.every(v=>t.includes(v))?m+2**i:m,0));
const lo=centers.map(v=>v|0),hi=centers.map(v=>Math.floor(v/4294967296));
function starCount(m){let stars=0;const a=m|0,b=Math.floor(m/4294967296);for(let i=0;i<21;i++)if((a&lo[i])===lo[i]&&(b&hi[i])===hi[i])stars++;return stars}
function shard(cert,E,rows,start,end){
  const price=fast(cert),slow=literal(cert),controls_checked=controls(cert,price),table={};
  if(start<0||start>=end||end>rows.length)throw Error('wrong stratum range');
  let checked=0;
  for(let i=start;i<end;i++){
    const [m,e,t,w]=rows[i];if(e!==E)throw Error('incorrect stratum');
    const v=price(m);if(v.edges!==e||v.total>BigInt(cert.bound_numerator_unreduced))throw Error('column or physical edge count');
    if(i%997===0||i===end-1){if(slow(m).total!==v.total)throw Error('ordered coefficient mismatch');checked++}
    const key=[e,starCount(m),v.p0,v.p1].join(','),r=table[key]??={count420:0,maximum:null,witness:null};
    r.count420+=7*w*(420/t);if(r.maximum===null||BigInt(r.maximum)<v.total){r.maximum=String(v.total);r.witness=m}
  }
  return {start,end,marked_total:rows.length,E,controls_checked,ordered_checks:checked,table};
}
function merge(shards,physical,E){
  shards.sort((a,b)=>a.start-b.start);let p=0,table={};
  for(const s of shards){if(s.start!==p||s.E!==E||s.marked_total!==shards[0].marked_total)throw Error('shard coverage');p=s.end;
    for(const [k,v] of Object.entries(s.table)){let r=table[k]??={count420:0,maximum:null,witness:null};
      r.count420+=v.count420;if(r.maximum===null||BigInt(r.maximum)<BigInt(v.maximum)){r.maximum=v.maximum;r.witness=v.witness}}
  }
  if(p!==shards[0].marked_total)throw Error('incomplete');
  let labelled=0;const expected=physical.rows.filter(r=>r[0]===E);
  if(Object.keys(table).length!==expected.length)throw Error('physical support mismatch');
  for(const r of expected){const key=r.slice(0,4).join(','),v=table[key];
    if(!v||v.count420!==420*r[4])throw Error('physical multiplicity mismatch '+key);
    v.labelled=r[4];labelled+=r[4];delete v.count420;
  }
  return {E,marked:p,labelled,ordered_checks:shards.reduce((s,x)=>s+x.ordered_checks,0),profiles:table};
}
module.exports={starCount,shard,merge};
if(require.main===module){
  const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path'),raw=fs.readFileSync(process.argv[2]),E=Number(process.argv[3]);
  if(crypto.createHash('sha256').update(raw).digest('hex')!=='36f31cb3e30fa353c83a4a23b20cfed5846594d9983cd4f881ec7cf4cdc18625')throw Error('wrong certificate');
  const rows=census(E).rows.filter(x=>x[1]===E),cert=parseExact(raw.toString('utf8'));
  if(process.argv[4]!==undefined)console.log(JSON.stringify(shard(cert,E,rows,Number(process.argv[4]),Number(process.argv[5]))));
  else console.log(JSON.stringify(merge([shard(cert,E,rows,0,rows.length)],JSON.parse(fs.readFileSync(path.join(__dirname,'joint-pair-moments.json'))),E)));
}
