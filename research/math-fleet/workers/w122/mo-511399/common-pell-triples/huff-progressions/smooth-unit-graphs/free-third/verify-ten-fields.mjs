import assert from 'node:assert/strict';
import fs from 'node:fs';
import {firstSieve} from '../../../../projective-grids/single-orbit-exponent-sieve.mjs';
import {balancedOrbits} from '../../../../projective-grids/balanced-pell-orbits.mjs';

const certificate=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const first=Number(process.argv[3]);
const last=process.argv[4]===undefined?first+1:Number(process.argv[4]);

function gcd(a,b) {
    while(b) [a,b]=[b,a%b];
    return a;
}
function squarefreeKernel(value) {
    let answer=1n;
    for(let prime=2n;prime*prime<=value;prime+=prime===2n?1n:2n) {
        let odd=false;
        while(value%prime===0n) {
            value/=prime;
            odd=!odd;
        }
        if(odd) answer*=prime;
    }
    return answer*value;
}
function field(a,b) {
    const common=gcd(a,b);
    return (a/common)*(b/common);
}
for(let index=first;index<last;++index) {
    const triple=certificate.triples[index];
    const expected=certificate.results[index];
    assert.equal(expected.i,index);
    assert.equal(expected.status,'closed');
    assert.equal(expected.error,undefined);
    const classes=triple.map(([h,d])=>squarefreeKernel(BigInt(h)*BigInt(d)));
    assert.equal(new Set(classes.map(String)).size,3);
    const [a,b,c]=expected.idx;
    assert.deepEqual([...expected.idx].sort(),[0,1,2]);
    const fields=[field(classes[a],classes[b]),field(classes[a],classes[c]),field(classes[b],classes[c])];
    assert.deepEqual(fields.map(String),expected.D);
    const row={X:expected.idx.map(j=>triple[j][0]),
               ds:expected.idx.map(j=>triple[j][1]),
               D:fields.map(String),per:[0,1,1]};
    const actual={i:index,idx:expected.idx,D:fields.map(String),
                  ...firstSieve(row,65000,850,60000,balancedOrbits,false)};
    assert.deepEqual(actual,expected);
    console.log(JSON.stringify(actual));
}
