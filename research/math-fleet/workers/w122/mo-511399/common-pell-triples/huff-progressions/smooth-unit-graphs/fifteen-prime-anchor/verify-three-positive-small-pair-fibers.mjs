import assert from 'node:assert/strict';
import fs from 'node:fs';
import {genericCover} from '../../../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const fibers=JSON.parse(fs.readFileSync(new URL('./three-positive-small-pair-fibers.json',import.meta.url),'utf8'));
for(const fiber of fibers) {
    assert.deepEqual(genericCover(fiber.abc),fiber);
    for(const [x,y] of fiber.marks) {
        const product=fiber.abc.reduce((v,a)=>v*(1n+BigInt(a)*BigInt(x)),1n);
        assert.equal(product,BigInt(y)**2n);
    }
    console.log(JSON.stringify({abc:fiber.abc,marks:fiber.marks,verdict:'complete'}));
}
