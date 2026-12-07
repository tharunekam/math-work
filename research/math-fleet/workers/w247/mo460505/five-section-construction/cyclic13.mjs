import assert from 'node:assert/strict'
import {cyclicCases} from './model.mjs'
const cases=cyclicCases()
assert.equal(cases.length,32)
assert.equal(cases.filter(c=>c.dimension===0).length,28)
assert.equal(cases.filter(c=>c.dimension===1).length,4)
assert(cases.every(c=>!c.lifts))
console.log(JSON.stringify(cases,null,2))
