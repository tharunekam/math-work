'use strict';
const fs=require('node:fs'),z=require('node:zlib'),path=require('node:path'),crypto=require('node:crypto');
const d=__dirname,m=JSON.parse(fs.readFileSync(path.join(d,'manifest.json'))),f=[1n];
for(let k=1;k<=28;k++)f.push(f[k-1]*BigInt(k));
const prefixes=[],names=new Set();let strict=0n,eq=0n,open=0n,leaves=0,ends=0;
for(const part of m.parcels){
  if(names.has(part.name))throw Error('duplicate parcel');names.add(part.name);
  const ascii=part.encoding==='base64-gzip',raw=fs.readFileSync(path.join(d,'data',part.name+(ascii?'.json.gz.b64':'.json.gz')));
  if(raw.length!==part.bytes||crypto.createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex')!==part.sha)throw Error('blob mismatch '+part.name);
  const doc=JSON.parse(z.gunzipSync(ascii?Buffer.from(raw.toString('ascii').trim(),'base64'):raw));
  if(doc.naturalPermanent!==m.naturalPermanent)throw Error('baseline');
  let se=0n,ee=0n,oe=0n,lc=0;
  for(const row of doc.rows){
    const p=row.p.fixedPrefix||[row.p.first],r=row.r;
    if(p.length<1||p.length>28||new Set(p).size!==p.length||p.some(k=>!Number.isInteger(k)||k<1||k>28))throw Error('prefix labels');
    const key=p.join(',')+',';
    if(prefixes.some(k=>key.startsWith(k)||k.startsWith(key)))throw Error('cylinders overlap');prefixes.push(key);
    const unreached=new Set(row.p.open.map(x=>x.join(',')));let closed=0;
    for(const item of row.ends||[]){if(item.prefix.length!==28||!unreached.delete(item.prefix.join(',')))throw Error('orphan endpoint');closed++;}
    const s=BigInt(r.strict)+BigInt(closed),e=BigInt(r.identity),o=BigInt(r.open)-BigInt(closed);
    if(s<0n||e<0n||o<0n||s+e+o!==f[28-p.length]||e>1n||e===1n&&!p.every((k,i)=>k===i+1))throw Error('cylinder weight');
    se+=s;ee+=e;oe+=o;lc+=r.leaves;ends+=closed;
  }
  const q=doc.receipt;if(q.records!==doc.rows.length||q.leaves!==lc||q.strict!==String(se)||q.identity!==String(ee)||q.open!==String(oe))throw Error('parcel subtotal');
  strict+=se;eq+=ee;open+=oe;leaves+=lc;
}
if(strict+eq+open!==f[28]||eq!==1n||open!==0n)throw Error('factorial ledger');
const ans={records:prefixes.length,leaves,strict:String(strict),identity:String(eq),open:String(open)};
for(const k of Object.keys(ans))if(ans[k]!==m.expected[k])throw Error('manifest '+k);
console.log(JSON.stringify({n:29,...ans,endpointProofs:ends,total:String(f[28])}));
