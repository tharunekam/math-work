// Reconstruct a binary RUP proof for a source-bound original historical frontier child.
import {readFileSync, writeFileSync} from 'node:fs'
import {join} from 'node:path'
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
    const used = new Set(), hints = []
    function derive(id, inferred) {
        if (!id || used.has(id)) return
        for (const v of db[id-1]) {
            if (v === inferred) continue
            if (value[Math.abs(v)] !== -Math.sign(v)) throw new Error('Missing antecedent')
            derive(reason[Math.abs(v)], -v)
        }
        used.add(id)
        hints.push(id)
    }
    derive(conflict)
    return {value,hints}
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

const steps = []
let visits=0
function learn(assumptions,hints) {
    steps.push([assumptions.map(x => -x),hints])
    return db.length+steps.length
}
function prove(assumptions) {
    if (++visits > Number(budgetText)) return 0
    const {value,hints} = propagate(assumptions)
    if (hints) return learn(assumptions,hints)
    const v=choose(value)
    if (!v || assumptions.length>=55) return 0
    const before=steps.length
    const red=prove([...assumptions,v])
    if (!red) return 0
    const blue=prove([...assumptions,-v])
    if (!blue) {
        steps.length=before
        return 0
    }
    return learn(assumptions,[red,blue])
}

if (!prove([])) {
    console.log(JSON.stringify({path,visits,result:'open within search budget'}))
    process.exit(0)
}
const checked=[...db]
for (const [claim,hints] of steps) {
    const truth=new Set(claim.map(x=>-x))
    let closed=false
    hints.forEach((h,n) => {
        if (h < 1 || h > checked.length) throw new Error('Forward or missing row')
        const row=checked[h-1]
        if (row.some(v=>truth.has(v))) throw new Error('Satisfied premise')
        const free=row.filter(v=>!truth.has(-v))
        if (free.length===0 && n+1===hints.length) closed=true
        else if (free.length===1) truth.add(free[0])
        else throw new Error('Invalid unit chain')
    })
    if (!closed) throw new Error('Incomplete contradiction')
    checked.push(claim)
}
if (steps.at(-1)[0].length) throw new Error('Expected empty final clause')
const data={frontier:6,path,cube,base_formula_sha256:sourceHash,frontier_sha256:projections.base_sha256,
    original_clauses:original.length,algorithm:'DPLL shortest positive original row with max-incidence split and hint dependency slice; no added clauses',steps}
const bytes=JSON.stringify(data)+'\n'
writeFileSync(output,bytes)
console.log(JSON.stringify({path,visits,steps:steps.length,hints:steps.reduce((a,s)=>a+s[1].length,0),sha256:hash(bytes)}))
