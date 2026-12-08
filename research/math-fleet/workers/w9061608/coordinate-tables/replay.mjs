import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, resolve, join } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const [archiveRoot, priorFile, output] = process.argv.slice(2);
if (!archiveRoot || !priorFile || !output) throw Error('usage: node replay.mjs W402_COMPLETE QUOTA_LEAN OUTPUT');
const here = dirname(fileURLToPath(import.meta.url));
const archive = pathToFileURL(resolve(archiveRoot, 'direct') + '/');
const { verifyDirect } = await import(new URL('verify.mjs', archive));
const { expandBank } = await import(new URL('packed/permutations.mjs', archive));
const { unpackWire } = await import(new URL('packed/wire.mjs', archive));
const digest = data => createHash('sha256').update(data).digest('hex');

function audit(order,wire,bank,verify){
  const result={order, nodes:0, copies:0, included:0, checkedMaps:0, coordinateApplications:0,
    cachedEntries:0, verifiedDirectedEdges:0, markedVertices:0, outOfRangeKeys:0};
  const visits=verify(order,wire,bank,{reuse(_event,_slot,source,sm,target,tm,image){
    result.copies++;
    if(source.length<=target.length && (sm&tm)===sm && source.every((r,i)=>(r&target[i])===r)){
      result.included++;return;
    }
    const cache=Array.from({length:source.length},(_,i)=>image[i]);
    const lookup=i=>{if(i>=cache.length)result.outOfRangeKeys++;const label=i<cache.length?cache[i]:image[i];
      if(label!==image[i])throw Error('cache changed an embedding');result.coordinateApplications++;return label;};
    result.checkedMaps++;result.cachedEntries+=source.length;
    let seen=0;
    for(let i=0;i<source.length;i++){if(seen&(1<<lookup(i)))throw Error('noninjective reference');seen |=1<<lookup(i);}
    for(let i=0;i<source.length;i++){
      if(lookup(i)>=target.length)throw Error('out-of-range image');
      if(sm&(1<<i)){result.markedVertices++;if(!(tm&(1<<lookup(i))))throw Error('lost mark');}
      for(let bits=source[i];bits;){
        const k=31-Math.clz32(bits);bits^=1<<k;
        if(!(target[lookup(i)]&(1<<lookup(k))))throw Error('lost edge');result.verifiedDirectedEdges++;
      }
    }
  }});
  result.nodes=visits.nodes;if(result.copies!==visits.embeddings)throw Error('reference count mismatch');
  return result;
}

const orders = [];
for (let order = 3; order <= 21; order++) {
  const name = 'packed/order' + String(order).padStart(2, '0') + '.json';
  const data = JSON.parse(readFileSync(new URL(name, archive)));
  orders.push(audit(order, unpackWire(Buffer.from(data.wire, 'base64')),
    expandBank(order, Buffer.from(data.bank, 'base64')), verifyDirect));
}
const totals = Object.fromEntries(Object.keys(orders[0]).filter(k => k !== 'order')
  .map(k => [k, orders.reduce((a, r) => a + r[k], 0)]));
const recorded = JSON.parse(readFileSync(join(here, 'profile.json')));
if (JSON.stringify({totals, orders}) !== JSON.stringify(recorded)) throw Error('physical replay disagrees');
let source = readFileSync(priorFile, 'utf8');
if (digest(source) !== '9fb29049a2032f868a594fdaa9d2b0c0d738a1dcf39dd9fa7b54ec6e45ed9593') throw Error('unexpected quota candidate');
for (const [old, replacement] of JSON.parse(readFileSync(join(here, 'edits.json')))) {
  if (source.split(old).length !== 2) throw Error('nonunique source edit');
  source = source.replace(old, replacement);
}
if (digest(source) !== '2f035ac6e1b5304c540a42a5f7cb24576c520cdaa2a502ae43f45f8b1670f074' || Buffer.byteLength(source) !== 523987) {
  throw Error('unexpected combined proof');
}
mkdirSync(output, {recursive:true});
writeFileSync(join(output, 'Candidate.lean'), source);
console.log(JSON.stringify({source_sha256:digest(source), bytes:Buffer.byteLength(source), totals}));
