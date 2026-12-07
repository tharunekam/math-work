import assert from 'node:assert/strict';
import fs from 'node:fs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const expected=JSON.parse(fs.readFileSync(new URL('./two-four-input-fibers.json',import.meta.url),'utf8'));
for(const fiber of expected) {
    const actual=genericCover(fiber.abc);
    assert.deepEqual(actual,fiber);
    for(const [input,ordinate] of actual.marks) {
        const x=BigInt(input);
        const y=BigInt(ordinate);
        assert.equal(fiber.abc.reduce((value,coefficient)=>value*(1n+BigInt(coefficient)*x),1n),y*y);
    }
    console.log(JSON.stringify({abc:fiber.abc,classes:fiber.classes.length,marks:fiber.marks,verdict:'complete'}));
}
