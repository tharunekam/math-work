// Reproduce guard-counts.json from the two pinned files in the historical checkout.
import { readFileSync } from "node:fs"
import { createHash } from "node:crypto"
import { strict as assert } from "node:assert"
function source(path, blob) {
  const b = readFileSync(path)
  assert.equal(createHash("sha1").update("blob " + b.length + "\0").update(b).digest("hex"), blob)
  return b.toString("utf8")
}
const cert = source("lemmas/SunPeelingCertificateA639.lean","31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f")
const data = source("lemmas/SunDigitArithmeticDataA62e.lean","09101aa13e5d37848fab19cbea9d0891da3985f8")
function table(s, name) {
  const body = s.match(new RegExp("def " + name + " : List [A-Za-z]+ := \\[([^\\]]*)\\]"))[1]
  return Array.from(body.matchAll(/\(([^()]+)\)/g), m => m[1].split(",").map(Number))
}
function scalar(s, name) {
  return BigInt(s.match(new RegExp("def " + name + " : Nat := (\\d+)"))[1])
}
function gcd(a,b) {
  while (b) [a,b] = [b,a%b]
  return a
}
let r = table(cert,"rows"), n = scalar(cert,"period")
const trace = [], primes = new Set(), steps = table(cert,"steps"), blocks = [], tight = []
let visits = 0, charged = 0, least = Infinity
assert.equal(steps.length,231)
for (let i=0; i<29; i++) {
  const chunk = table(data,"arithSteps"+i)
  assert.deepEqual(chunk,steps.slice(i*8,i*8+8))
  const first = trace.length, size = r.length
  let occurrence = 0, slack = Infinity
  for (const [q,e,k] of chunk) {
    const Q = BigInt(q), power = Q**BigInt(e)
    assert(q>1 && e>0 && n%power===0n && gcd(Q,n/power)===1n && k<q)
    for(let d=2; d*d<=q; d++) assert(q%d!==0)
    primes.add(q)
    const before=r.length, yes=[], no=[]
    for (const row of r) (BigInt(row[1])%power===0n ? yes : no).push(row)
    assert.equal(yes.length,k)
    visits+=before; occurrence+=before; charged+=k; slack=Math.min(slack,q-k)
    least=Math.min(least,q-k)
    if(q-k===1) tight.push({index:trace.length,radix:q,exponent:e,charged:k,before,after:no.length})
    trace.push({Q,yes})
    r=no; n/=Q
  }
  if(i<28) {
    assert.deepEqual(r,table(data,"arithRows"+(i+1)))
    assert.equal(n,scalar(data,"arithPeriod"+(i+1)))
  }
  blocks.push({block_index:i,first_step_index:first,last_step_index:trace.length-1,
    rows_before:size,rows_after:r.length,checked_occurrences:occurrence,charged:size-r.length,
    minimum_guaranteed_digits:slack,post_period_digits:String(n).length})
}
assert.deepEqual(r,table(cert,"coreRows"))
assert.equal(n,2027025n)
const endpoint=String(n)
for(const [,m] of r) assert(m>1 && n%BigInt(m)===0n)
let total=r.length, checked=0
for(const {Q,yes} of trace.reverse()) {
  for(const [,m] of yes) {
    const M=BigInt(m), d=M/Q
    assert(M===Q*d && d>0n && n%d===0n && gcd(Q,n/d)===1n)
    checked++; total++
  }
  n*=Q
}
assert.equal(n,scalar(cert,"period"))
assert.equal(total,table(cert,"rows").length)
console.log(JSON.stringify({
  source:"lemmas/SunPeelingCertificateA639.lean",
  source_blob:"31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f",
  computation:"Count active occurrences before every indexed deletion, filter only when the modulus is divisible by q^exponent, compare excluded multiplicity with the third step coordinate. Sum step-array lengths in blocks of eight, matching the source segmentation. Counts describe the arithmetic witness workload by row occurrence; not measured compiler operations.",
  steps:steps.length,core_rows:r.length,active_row_visits:visits,charged_occurrences:charged,
  minimum_slack:least,tight_steps:tight,blocks,
  arithmetic_data_blob:"09101aa13e5d37848fab19cbea9d0891da3985f8",
  comparison:"All 29 explicit step chunks, 28 intermediate ordered row arrays and 28 intermediate periods matched independently regenerated boundaries. Final period 2027025 with 48 rows. Not kernel evidence.",
  forward_stage_checks:{checked_stages:trace.length,distinct_prime_radices:primes.size,end_period:endpoint},
  backward_checks:{charged_rows:checked,terminal_rows:r.length,total,period_recovered:n===scalar(cert,"period")}
},null,2))
