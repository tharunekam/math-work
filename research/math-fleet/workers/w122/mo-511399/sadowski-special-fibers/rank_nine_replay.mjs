import {readFileSync,writeFileSync} from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {ellipticRatios} from './archimedean_tools.mjs';
const [,row,proof]=JSON.parse(readFileSync('wide-rank-nine-15352.json'));
const runs=JSON.parse(gunzipSync(Buffer.from(readFileSync('rank-nine-lattices.json.gz.b64','utf8'),'base64')));
const precision=proof.scale[0]+110;
const data=ellipticRatios({coefficients:row.abc.map(String),points:row.reduced},precision,8);
const output=[];
for(const run of runs){
    const shrink=10n**BigInt(precision-run.scaleDigits);
    const weights=data.theta.map(([lo,hi])=>{
        const x=lo/shrink;
        if(x!==hi/shrink)throw Error('insufficient interval precision');
        return String(x);
    });
    if(JSON.stringify(weights)!==JSON.stringify(run.weights))throw Error('weight mismatch');
    output.push({scale:run.scaleDigits,weights_sha256:createHash('sha256').update(JSON.stringify(weights)).digest('hex')});
}
writeFileSync('rank-nine-independent-floors.json',JSON.stringify({precision,runs:output})+'\n');
console.log('All 18 elliptic logarithm floors agreed',output);
