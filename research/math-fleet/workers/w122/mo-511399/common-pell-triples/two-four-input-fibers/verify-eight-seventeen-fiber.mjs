import assert from 'node:assert/strict';
import fs from 'node:fs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const expected=JSON.parse(fs.readFileSync(new URL('./eight-seventeen-fiber.json',import.meta.url),'utf8'));
const actual=genericCover(expected.abc);
assert.deepEqual(actual,expected);
for(const [input,ordinate] of actual.marks) {
    const x=BigInt(input);
    const y=BigInt(ordinate);
    assert.equal(actual.abc.reduce((value,coefficient)=>value*(1n+BigInt(coefficient)*x),1n),y*y);
}
console.log(JSON.stringify({abc:actual.abc,classes:actual.classes.length,marks:actual.marks,verdict:'complete'}));
