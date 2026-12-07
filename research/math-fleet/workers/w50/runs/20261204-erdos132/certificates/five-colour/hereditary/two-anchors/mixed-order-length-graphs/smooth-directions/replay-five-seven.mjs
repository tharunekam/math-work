import {allDirections} from './sparse-directions.mjs';
import {readFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert';
for(const [p,D] of [[5,10**7],[7,14**6]]){
 const r=allDirections({denominator:D,slots:2*p,otherPrime:p,triangleFree:true});
 deepStrictEqual(r,JSON.parse(readFileSync(new URL('sparse-'+p+'-receipt.json',import.meta.url),'utf8')));
 console.log(JSON.stringify({p,nodes:r.calls.reduce((s,row)=>s+row.nodes,0),divisors:r.divisors}));
}
