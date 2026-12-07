'use strict';
const fs=require('node:fs'),path=require('node:path');
const repo=process.argv[2],dir=process.argv[3]||__dirname;
if(!repo) throw Error('node replay.cjs PATH_TO_W853_WORKER PACKET_DIRECTORY');
const verify=require(path.resolve(repo,'arithmetic/column-block-capacity/verify-prefix-shard.js')).verifyShard;
const records=JSON.parse(fs.readFileSync(path.join(dir,'packets.json'),'utf8'));
const expected=JSON.parse(fs.readFileSync(path.join(dir,'receipts.json'),'utf8'));
if(records.length!==expected.length)throw Error('receipt cardinality');
const seen=new Set();let sum=0n,identity=0n,open=0n,leaves=0;
for(let i=0;i<records.length;i++){
 const p=records[i], k=p.fixedPrefix||[p.first];if(p.n!==28||p.analyticEnergy!=='reflection-scale-panel'||seen.has(k.join(',')))throw Error('duplicate prefix or wrong order');
 for(const s of seen)if(k.join(',').startsWith(s+',')||s.startsWith(k.join(',')+','))throw Error('nested prefixes');seen.add(k.join(','));
 const result=verify(p);if(JSON.stringify(result)!==JSON.stringify(expected[i]))throw Error('receipt mismatch '+i);
 sum+=BigInt(result.strict);identity+=BigInt(result.identity);open+=BigInt(result.open);leaves+=result.leaves;
}
console.log(JSON.stringify({n:28,sectors:seen.size,leaves,strict:String(sum),identity:String(identity),open:String(open)}));
