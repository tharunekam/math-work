import {readFileSync, writeFileSync} from 'node:fs'
import {spawnSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import {strict as assert} from 'node:assert'
const parser='numeric/fixed-trace-feasibility/analyze.mjs'
const source=readFileSync(parser,'utf8')
assert.equal(createHash('sha1').update('blob '+Buffer.byteLength(source)+'\0').update(source).digest('hex'),'f7f391b68670256d3e18c574e73097caab4b81d2')
const cut=source.indexOf('if (only10) {')
assert(cut>0)
const indices=process.argv.slice(2).map(Number)
assert(indices.length && indices.every(i=>Number.isSafeInteger(i)&&0<=i&&i<990))
const driver=source.slice(0,cut)+'\nprocess.stdout.write(JSON.stringify('+JSON.stringify(indices)+'.map(i=>processCase(i,raw,inputs))));'
const step=spawnSync(process.execPath,['--input-type=module','-','--parents','../../hosted/pinned.lean'],{input:driver,cwd:'numeric/fixed-trace-feasibility',maxBuffer:30000000})
if(step.status!==0) throw Error(step.stderr.toString())
for(const t of JSON.parse(step.stdout)){
  console.log(t.index,t.parents.length,t.parents.flat().length)
  writeFileSync('case-'+t.index+'.json',JSON.stringify(t))
}

