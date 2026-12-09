import fs from 'node:fs'
import crypto from 'node:crypto'
import path from 'node:path'
import {encode16,admissible} from './formula.mjs'
const sha = data => crypto.createHash('sha256').update(data).digest('hex')
const src = fs.readFileSync(process.argv[2])
if (sha(src) !== 'aa31b6ff6c9c504b39757ba267abad09db128101d98ee9335c8dc39e52215222') throw Error('candidate mismatch')
const mask = BigInt(src.toString().match(/private def selectedMask : Nat := (0x[0-9a-f]+)/)[1])
const {vars,clauses,ids}=encode16()
const selected=clauses.filter((_,i)=>Boolean(mask >> BigInt(i) & 1n))
const bit = i => ids.get('o'+[i,i+1,i+2].join(','))
const constraints=[[bit(6)],[-bit(7)]]
for (let i=0;i<=11;i++) constraints.push([-bit(i),-bit(i+1),-bit(i+2)])
for (let i=0;i<=10;i++) constraints.push([bit(i),bit(i+1),bit(i+2),bit(i+3)])
const accepted=[]
for(let word=0;word<16384;word++){
 const truth=Object.fromEntries(Array.from({length:14},(_,k)=>[bit(k),Boolean((word>>k)&1)]))
 if(constraints.every(c=>c.some(lit=>truth[Math.abs(lit)]===(lit>0)))) accepted.push(word)
}
if(JSON.stringify(accepted)!==JSON.stringify(admissible())||accepted.length!==990||vars!==1925||clauses.length!==26849||selected.length!==9538) throw Error('dimensions or signs')
const receipt={source_sha256:sha(src),formula_generator_sha256:sha(fs.readFileSync(new URL('./formula.mjs',import.meta.url))),variables:vars,allowed_rows:constraints,admissible_words:accepted.length,formulas:{}}
for(const [label,rows] of [['full',clauses],['selected-allowed',selected.concat(constraints)]]){
 const data='p cnf '+vars+' '+rows.length+'\n'+rows.map(c=>c.join(' ')+' 0').join('\n')+'\n'
 fs.writeFileSync(label+'.cnf',data)
 receipt.formulas[label]={clauses:rows.length,bytes:Buffer.byteLength(data),sha256:sha(data)}
}
fs.writeFileSync('inputs.json',JSON.stringify(receipt,null,2)+'\n')
