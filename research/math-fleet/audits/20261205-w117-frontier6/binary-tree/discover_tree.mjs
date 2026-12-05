// Reconstruct a binary RUP proof for a source-bound original historical frontier child.
import {readFileSync, writeFileSync} from 'node:fs'
import {join} from 'node:path'
import {gzipSync} from 'node:zlib'
import {createHash} from 'node:crypto'

const [residualDir, projectionPath, path, output, budgetText = '1300'] = process.argv.slice(2)
const contents = readFileSync(join(residualDir, 'inputs/formula.cnf'))
const hash = x => createHash('sha256').update(x).digest('hex')
const sourceHash = '0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
if (hash(contents) !== sourceHash) throw new Error('Original CNF digest changed')
const frontierBytes = readFileSync(join(residualDir, 'frontier/signed-separation.json'))
const projections = JSON.parse(readFileSync(projectionPath))
if (hash(frontierBytes) !== projections.base_sha256) throw new Error('Original frontier digest changed')
const parent = JSON.parse(frontierBytes).frontier[6]
if (parent.index !== 6) throw new Error('Wrong frontier row')
const split = projections.projections.find(x => x.path === path).split
const cube = [...split, ...parent.cube]
const original = contents.toString('utf8').trim().split('\n').slice(1).map(row =>
    row.trim().split(/\s+/).slice(0,-1).map(Number))
if (original.length !== 21602) throw new Error('Wrong input row count')
const db = [...original, ...cube.map(v => [v])]
const occurrence = Array.from({length:557}, () => [])
const clauseSizes = Uint8Array.from(db, row => row.length)
const initialUnits = []
db.forEach((row,id) => {
    for (const v of row) occurrence[v+278].push(id)
    if (row.length === 1) initialUnits.push([row[0],id+1])
})
const positive = original.filter(row => row.length > 1 && row.every(x => x > 0))

function propagate(assumptions) {
    const value = new Int8Array(279)
    const reason = new Int32Array(279)
    const alive = clauseSizes.slice()
    const queue = [...assumptions.map(v => [v,0]), ...initialUnits]
    let conflict = 0
    outer: for (let j=0; j<queue.length; j++) {
        const [lit,source] = queue[j]
        const cell = Math.abs(lit), sign = Math.sign(lit)
        if (value[cell] === sign) continue
        if (value[cell] === -sign) {
            if (!source) throw new Error('Inconsistent decision stack')
            conflict = source
            break
        }
        value[cell] = sign
        reason[cell] = source
        for (const idx of occurrence[278-lit]) {
            if (--alive[idx] > 1) continue
            const row = db[idx]
            if (row.some(v => value[Math.abs(v)] === Math.sign(v))) continue
            const free = row.filter(v => value[Math.abs(v)] === 0)
            if (!free.length) {
                conflict = idx+1
                break outer
            }
            if (free.length !== 1) throw new Error('Broken propagation count')
            queue.push([free[0],idx+1])
        }
    }
    if (!conflict) return {value}
    return {value,conflict}
}

function choose(value) {
    let shortest = Infinity
    const counts = new Map()
    for (const row of positive) {
        if (row.some(v => value[v] === 1)) continue
        const free = row.filter(v => value[v] === 0)
        if (free.length > shortest) continue
        if (free.length < shortest) {
            shortest = free.length
            counts.clear()
        }
        for (const v of free) counts.set(v, (counts.get(v) || 0)+1)
    }
    return [...counts].sort((a,b) => b[1]-a[1] || b[0]-a[0])[0]?.[0]
}


const program = []
let visits = 0
function prove(assumptions) {
    if (++visits > Number(budgetText)) return false
    const {value,conflict} = propagate(assumptions)
    if (conflict) {
        program.push(0)
        return true
    }
    if (assumptions.length >= 62) return false
    const v = choose(value)
    if (!v) return false
    if (!prove([...assumptions,v]) || !prove([...assumptions,-v])) return false
    program.push(v)
    return true
}
if (!prove([])) {
    console.log(JSON.stringify({path,visits,result:'open within budget'}))
    process.exit(0)
}
const bytes = Buffer.alloc(2*program.length)
program.forEach((word,i) => bytes.writeUInt16LE(word,2*i))
const stream = gzipSync(bytes,{level:6})
writeFileSync(output,stream)
console.log(JSON.stringify({path,visits,operations:program.length,raw_sha256:hash(bytes),
                           gzip_sha256:hash(stream),gzip_bytes:stream.length}))
