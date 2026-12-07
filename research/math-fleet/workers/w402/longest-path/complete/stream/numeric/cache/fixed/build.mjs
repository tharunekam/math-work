import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {build as slotBuild} from '../build.mjs';

export function build(dir){
 const original=slotBuild(dir);
 const expected=JSON.parse(readFileSync(new URL('../orders.json',import.meta.url)));
 if(JSON.stringify(original)!==JSON.stringify(expected))throw Error('frozen eight-bit slot packet changed');
 for(const row of original){
  const tag=String(row.order).padStart(2,'0');
  for(const [module,field]of [['Packet','source_sha256'],['Codec','fixture_sha256']]){
    const path=join(dir,module+tag+'.lean');
    const base=readFileSync(path,'utf8');
    const content=base.replaceAll('LongestPath.Slot','LongestPath.Fixed')
      .replace('import SlotBridge','import FixedBridge').replace('import SlotStream','import FixedStream');
    writeFileSync(path,content);
    row[field]=createHash('sha256').update(content).digest('hex');
  }
 }
 return original;
}
if(process.argv[1]&&import.meta.url.endsWith('/'+process.argv[1].split(/[\\/]/).pop()))console.log(JSON.stringify(build(process.argv[2]),null,2));
