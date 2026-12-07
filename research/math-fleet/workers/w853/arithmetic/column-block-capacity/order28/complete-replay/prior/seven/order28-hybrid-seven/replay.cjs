'use strict';
const fs=require('node:fs'),path=require('node:path'),verify=require(path.resolve(process.argv[2],'arithmetic/column-block-capacity/verify-prefix-shard.js')).verifyShard;
let total=0n,leaves=0;for(const d of [7,8,1,2]){const raw=JSON.parse(fs.readFileSync(path.join(__dirname,(d>2?'first-':'inner-')+d+'.json'),'utf8'));const rows=d>2?[raw]:raw;
 if(rows.length!==(d>2?1:7))throw Error('partition length');
 for(let k=0;k<rows.length;k++){const {p,r}=rows[k],expected=d>2?[d]:[d,13-k];
 if(p.n!==28||p.first!==d||(p.fixedPrefix||[p.first]).join(',')!==expected.join(',')||p.analyticEnergy!=='reflection-scale-panel')throw Error('scope');
 const q=verify(p);if(q.identity!=='0'||q.open!=='0'||JSON.stringify(r)!==JSON.stringify(q))throw Error('invalid receipt');total+=BigInt(q.strict);leaves+=q.leaves;}}
console.log(JSON.stringify({n:28,sectors:16,leaves,strict:String(total),identity:'0',open:'0'}));
