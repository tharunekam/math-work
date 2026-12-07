import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

/* Enumerate the unsaturated old blocks that partition the 55 points. */
function pencilCovers(blocks) {
  const candidates = blocks.map((points, id) => ({points, id})).filter(row => row.points.length < 6)
  const through = Array.from({length: 55}, () => [])
  for (const {points, id} of candidates) for (const x of points) through[x].push(id)
  const masks = blocks.map(points => points.reduce((s, x) => s | (1n << BigInt(x)), 0n))
  const covers = [], chosen = []
  function visit(remaining) {
    if (remaining === 0n) {
      covers.push(chosen.slice().sort((a,b) => a-b))
      return
    }
    let best
    for (let x=0; x<55; x++) {
      if ((remaining & (1n << BigInt(x))) === 0n) continue
      const next = through[x].filter(row => (remaining & masks[row]) === masks[row])
      if (!next.length) return
      if (best === undefined || next.length < best.length) best = next
    }
    for (const row of best) {
      chosen.push(row)
      visit(remaining ^ masks[row])
      chosen.pop()
    }
  }
  visit((1n << 55n)-1n)
  return covers
}

const records = readFileSync(process.argv[2] ?? new URL('./five-frontier.jsonl',import.meta.url),'utf8')
  .trim().split('\n').map(line=>JSON.parse(line))
assert.equal(records.length, 10)
const matrixCounts = new Map()
for (const {index,bases} of records) {
  assert.equal(bases.length,13)
  const rows = bases.flatMap(base => Array.from({length:11},(_,g) =>
    base.map(x => x - x%11 + (x%11+g)%11).sort((a,b)=>a-b)))
  const counts = Array.from({length:55},() => new Uint8Array(55))
  for (const row of rows) {
    assert.ok(row.length >= 2 && row.length <= 6)
    assert.equal(new Set(row).size,row.length)
    assert.ok(row.every(x => Number.isInteger(x) && x>=0 && x<55))
    for (const x of row) for (const y of row) counts[x][y]++
  }
  for(let x=0;x<55;x++) for(let y=0;y<55;y++) assert.equal(counts[x][y], x===y ? 13 : 1)
  const covers = pencilCovers(rows)
  assert.deepEqual(covers,[Array.from({length:11},(_,g)=>g)])
  assert.ok(rows.slice(0,11).every(row => row.length===5))
  matrixCounts.set(index,(matrixCounts.get(index) ?? 0)+1)
}
console.log(JSON.stringify({partialStructures:records.length,perMatrix:Object.fromEntries(matrixCounts),
  points:55,rows:143,pairsVerifiedPerStructure:1485,replication:13,
  pencilCoverLengths:[11],candidateThirteenBlockPencils:0}))
