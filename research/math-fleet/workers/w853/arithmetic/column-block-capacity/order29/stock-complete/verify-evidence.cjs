'use strict';
// Compare the independent stock records against the immutable search packets.
const fs = require('node:fs');
const path = require('node:path');
const zlib = require('node:zlib');
const crypto = require('node:crypto');
const dir = __dirname;
const read = (...parts) => fs.readFileSync(path.join(dir,...parts));
const json = (...parts) => JSON.parse(read(...parts));
const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
const sha = b => crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
const mf = json('proof','manifest.json');
const found = new Set();
const terminal = new Map();
for(const file of fs.readdirSync(path.join(dir,'terminal-ratios'))) {
  const row=json('terminal-ratios',file);
  for(const e of row.strictEndpoints) {
    const key=row.name+'/'+e.prefix.join(',');
    if(terminal.has(key))throw Error('duplicate terminal');
    const num=BigInt(e.ratioNumerator),den=BigInt(e.ratioDenominator);
    if(den<=0n||num<=den||String(num*1000000000000n/den-1000000000000n)!==e.excessTrillionths)throw Error('terminal rational');
    terminal.set(key,e);
  }
}
const totals={records:0,leaves:0,strict:0n,identity:0n,open:0n};
const groups={historical:0,direct:0,ranges:0};
let checkedTerminals=0;
for(const part of mf.parcels) {
  if(found.has(part.name))throw Error('duplicate parcel name');
  found.add(part.name);
  const ascii=part.encoding==='base64-gzip';
  const raw=read('proof','data',part.name+(ascii?'.json.gz.b64':'.json.gz'));
  if(raw.length!==part.bytes||sha(raw)!==part.sha)throw Error('parcel digest '+part.name);
  const doc=JSON.parse(zlib.gunzipSync(ascii?Buffer.from(raw.toString('ascii').trim(),'base64'):raw));
  const dirs=['historical','direct','ranges'].filter(k=>fs.existsSync(path.join(dir,k,part.name+'.json')));
  if(dirs.length!==1)throw Error('expected one stock verdict '+part.name);
  const kind=dirs[0],receipt=json(kind,part.name+'.json');groups[kind]++;
  if((receipt.sourceParcel||receipt.sha||receipt.source)!==part.sha||!same(receipt.receipt,doc.receipt))throw Error('stock receipt '+part.name);
  if(kind==='historical') {
    if(receipt.individualRows.length!==doc.rows.length)throw Error('historical row count');
    doc.rows.forEach((row,i)=>{if(!same(receipt.individualRows[i].original,row.r)||!same(receipt.individualRows[i].fullEndpoints,row.ends||[]))throw Error('historical stock row');});
  }
  if(kind==='ranges') {
    if(doc.rows.length!==1||!same(receipt.r,doc.rows[0].r))throw Error('stock range join');
    const indexed={};
    for(const [label,id] of Object.entries(receipt.stockInputs)){
      const bytes=read('range-inputs',part.name,label+'.json');
      const x=JSON.parse(bytes);
      if(sha(bytes)!==id||x.name!==part.name||x.proofBlob!==part.sha)throw Error('stock slice identity');
      indexed[label]=x.value;
    }
    const p=doc.rows[0].p,base=indexed.fixed,ends=indexed.endpoints;
    const cuts=Object.entries(indexed).filter(([key])=>/^\d+-\d+$/.test(key)).map(([,x])=>x).sort((a,b)=>a.lo-b.lo);
    let next=0,weight=0n,min=null;
    for(const x of cuts){if(x.lo!==next||x.hi<=x.lo)throw Error('incomplete stock profile range');next=x.hi;weight+=BigInt(x.strict);if(x.min!==null&&(min===null||BigInt(x.min)<min))min=BigInt(x.min);}
    if(next!==p.profiles.length||!same(ends,doc.rows[0].ends.map(x=>x.excessTrillionths)))throw Error('range coverage');
    const r={...base,strict:String(BigInt(base.strict)+weight),open:String(BigInt(base.open)-weight),references:next,leastBlockLogLowerTrillionths:min===null?null:String(min)};
    if(!same(r,receipt.r))throw Error('independent stock subtotal');
  }
  for(const row of doc.rows)for(const e of row.ends||[]){
    const key=part.name+'/'+e.prefix.join(','),c=terminal.get(key);
    if(!c||!same(c.weights,e.weights)||!same(c.groups,e.groups)||c.excessTrillionths!==e.excessTrillionths)throw Error('missing terminal proof');
    terminal.delete(key);checkedTerminals++;
  }
  for(const k of ['records','leaves'])totals[k]+=doc.receipt[k];
  for(const k of ['strict','identity','open'])totals[k]+=BigInt(doc.receipt[k]);
}
if(terminal.size||checkedTerminals!==50||groups.historical!==15||groups.direct!==27||groups.ranges!==16)throw Error('evidence census');
const verified={records:totals.records,leaves:totals.leaves,strict:String(totals.strict),identity:String(totals.identity),open:String(totals.open)};
if(!same(verified,mf.expected))throw Error('full-order totals');
console.log(JSON.stringify({n:29,parcels:found.size,groups,...verified,checkedTerminals}));
