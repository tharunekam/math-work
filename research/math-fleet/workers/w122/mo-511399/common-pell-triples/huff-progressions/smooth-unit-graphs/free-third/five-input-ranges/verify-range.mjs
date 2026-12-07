import fs from 'node:fs';
import assert from 'node:assert/strict';
import {firstSieve} from '../../../../../projective-grids/single-orbit-exponent-sieve.mjs';
import {balancedOrbits} from '../../../../../projective-grids/balanced-pell-orbits.mjs';
import {factor} from '../../../../../projective-grids/complete-three-fibers.mjs';

const checkpoint=JSON.parse(fs.readFileSync(new URL('../five-input-extension.json',import.meta.url),'utf8'));
const packet=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
function gcd(a,b) {
    while(b) [a,b]=[b,a%b];
    return a;
}
function combine(a,b) {
    const g=gcd(a,b);
    return a/g*(b/g);
}
for(const receipt of packet.results) {
    assert.equal(receipt.status,'closed');
    const triple=checkpoint.cover[receipt.i].triple;
    const classes=triple.map(([h,d])=>{
        const kernel=factor(h).reduce((v,[p,e])=>e%2?v*BigInt(p):v,1n);
        return combine(kernel,BigInt(d));
    });
    assert.equal(new Set(classes.map(String)).size,3);
    const fields=[[0,1],[0,2],[1,2]].map(([i,j])=>String(combine(classes[i],classes[j])));
    assert.deepEqual(fields,receipt.D);
    const row={X:triple.map(p=>p[0]),ds:triple.map(p=>p[1]),D:fields,
               per:fields.map((_,index)=>index===receipt.firstIndex?0:1)};
    const actual=firstSieve(row,65000,850,100000,balancedOrbits,false);
    for(const [key,value] of Object.entries(actual)) assert.deepEqual(value,receipt[key]);
}
assert.equal(packet.results.length,packet.range[1]-packet.range[0]);
assert(packet.results.every((receipt,index)=>receipt.i===packet.range[0]+index));
process.stdout.write(JSON.stringify({range:packet.range,verified:packet.results.length})+'\n');
