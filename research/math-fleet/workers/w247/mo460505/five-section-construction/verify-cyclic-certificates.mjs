import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {cyclicCases} from './model.mjs'

const input=JSON.parse(readFileSync(new URL('./cyclic13-certificates.json',import.meta.url)))
const cases=cyclicCases()
const points=Array.from({length:13},(_,i)=>i)
const heavy=[[0,1,4],[0,2,7]]
assert.equal(input.length,32)
for(const [index,record] of input.entries()){
  assert.deepEqual(record.lightTriples,cases[index].lightTriples)
  const weights=Array.from(record.weights,Number)
  assert.equal(weights.length,78)
  assert(weights.every(x=>Number.isInteger(x)&&x>=0&&x<5))
  const rows=heavy.flatMap((H,a)=>points.map(t=>({
    H:H.map(x=>(x+t)%13),T:record.lightTriples[a].map(x=>(x+t)%13)
  })))
  const result=Array(78).fill(0)
  let eq=0
  for(let x=0;x<13;x++)for(let y=0;y<x;y++){
    const coefficient=weights[eq++]
    for(const [h,{H,T}] of rows.entries()){
      const B=[...H,...T]
      if(!B.includes(x)||!B.includes(y))continue
      for(let j=0;j<3;j++)result[3*h+j]+=coefficient*(Number(T[j]===x)-Number(T[j]===y))
    }
  }
  const target=Array(78).fill(0)
  if('light' in record.condition) {
    assert(Number.isInteger(record.condition.light)&&record.condition.light>=0&&record.condition.light<78)
    target[record.condition.light]=1
  } else {
    const {pair:[x,y],rows:[h,k]}=record.condition
    assert(x!==y&&h!==k)
    for(const [row,sign] of [[h,1],[k,-1]]){
      const {H,T}=rows[row], B=[...H,...T]
      assert(B.includes(x)&&B.includes(y))
      for(let j=0;j<3;j++)target[3*row+j]+=sign*(Number(T[j]===x)-Number(T[j]===y))
    }
  }
  assert(result.every((s,j)=>(s-target[j])%5===0))
}
console.log('32 field-linear impossibility certificates verified')
