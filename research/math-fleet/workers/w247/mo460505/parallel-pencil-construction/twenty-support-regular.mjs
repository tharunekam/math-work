import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { enumerateSignedColumns } from './seventeen-support-global-interchange.mjs'
import { ternary } from './paley-parallel.mjs'

const models = JSON.parse(readFileSync(
  new URL('./twenty-support-classification.json', import.meta.url),
)).models
const groups = Array.from({length:11}, (_,i)=>i)
const selected = process.argv[2] === undefined ? null : Number(process.argv[2])
const cases = []
for (const {index,common,singles} of models) {
  if (selected !== null && selected !== index) continue
  const blocks = [...common,...common,...singles]
  const dimensions = {}
  let firstWitness = null
  const scan = enumerateSignedColumns(blocks,groups,10000000,columns => {
    const rows = blocks.flatMap((block,h) => [0,1].map(e =>
      groups.filter(g => block>>g&1).map(g => 2*g + ((columns[g]>>h&1)^e))))
    const occurrences = Array.from({length:22},()=>Array.from({length:22},()=>[]))
    for (const [h,row] of rows.entries()) {
      assert.equal(row.length,6)
      for (let i=0; i<6; i++) for (let j=0; j<i; j++)
        occurrences[row[j]][row[i]].push(h)
      for (let k=0; k<h; k++)
        assert(row.filter(x=>rows[k].includes(x)).length<=3)
    }
    for (let i=0; i<22; i++) for (let j=0; j<i; j++)
      assert.equal(occurrences[j][i].length,(i>>1)===(j>>1) ? 0 : 3)
    const result = ternary({rows,O:occurrences})
    assert.equal(result.d,0)
    dimensions[result.d] = (dimensions[result.d]||0)+1
    if (!firstWitness) firstWitness = columns.slice()
  })
  assert(!scan.stop)
  cases.push({index,binarySolutions:scan.solutions,dimensions})
  if (selected!==null) console.error(JSON.stringify({scan,firstWitness}))
}
if (selected===null) {
  assert.deepEqual(cases.filter(c=>c.binarySolutions).map(c=>[c.index,c.binarySolutions]),
    [[17,4],[39,8],[40,8],[44,16],[49,4]])
}
console.log(JSON.stringify(cases,null,2))
