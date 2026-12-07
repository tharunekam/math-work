import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {deepStrictEqual,ok} from 'node:assert';

const file=name=>fileURLToPath(new URL(name,import.meta.url));
const sum=bytes=>createHash('sha256').update(bytes).digest('hex');
const meta=JSON.parse(readFileSync(file('thick-siblings-manifest.json')));
const packed=Buffer.from(readFileSync(file(meta.file),'utf8').trim(),'base64');
deepStrictEqual(sum(packed),meta.compressed_sha256);
const raw=spawnSync('xz',['-dc'],{input:packed,maxBuffer:32*1024*1024});
deepStrictEqual(raw.status,0);
deepStrictEqual(sum(raw.stdout),meta.source_sha256);
const packet=JSON.parse(raw.stdout);
deepStrictEqual(Object.keys(packet).sort(),Object.keys(meta.regions).sort());
const label=process.argv[2];
if(!label) throw Error('Specify one original face: '+Object.keys(packet).join(', '));
ok(Object.hasOwn(packet,label));
const result=spawnSync(process.execPath,['--max-old-space-size=320',file('verify-thick-price-face.mjs'),'-'],{
 input:JSON.stringify(packet[label]),encoding:'utf8',maxBuffer:1024*1024});
if(result.status!==0) throw Error(result.stderr);
const actual=JSON.parse(result.stdout);
for(const [key,value] of Object.entries(meta.regions[label]))deepStrictEqual(actual[key],value);
console.log(JSON.stringify(actual,null,2));
