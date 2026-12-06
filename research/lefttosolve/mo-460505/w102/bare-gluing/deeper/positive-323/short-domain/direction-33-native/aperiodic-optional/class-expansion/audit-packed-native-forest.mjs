import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {auditArchivedRoot} from './audit-archived-native-forest.mjs';

export async function verifyNativeRootPack(packet){
  assert.equal(packet.format,'w102-complete-native-root-raw-objects-v1');
  assert.equal(packet.specimen,323);
  assert.deepEqual(packet.condition,[1297,33]);
  assert([1660,1664].includes(packet.primary));
  assert(Number.isInteger(packet.original)&&packet.original>=0&&packet.original<291);
  const entries=new Map(),accessed=new Set();
  for(const [name,expected,raw] of packet.files){
    assert(name==='root.json'||/^(?:\d+-\d+)(?:_\d+-\d+)*\.json$/.test(name));
    assert(!entries.has(name));
    const data=Buffer.from(raw);
    const id=createHash('sha1').update('blob '+data.length+'\0').update(data).digest('hex');
    assert.equal(id,expected,name);
    entries.set(name,JSON.parse(raw));
  }
  const result=await auditArchivedRoot(packet.primary,packet.original,async name=>{
    if(!entries.has(name))return null;
    accessed.add(name);
    return entries.get(name);
  });
  assert.equal(entries.get('root.json').source,packet.mathematical_source);
  assert.equal(accessed.size,entries.size);
  assert.equal(result.status,'excluded');
  assert.deepEqual(result,packet.audit);
  return result;
}

if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
  for(const file of process.argv.slice(2)){
    const checked=await verifyNativeRootPack(JSON.parse(readFileSync(file)));
    console.log(JSON.stringify(checked));
  }
}
