'use strict'
const fs=require('node:fs'),path=require('node:path')
const prior=JSON.parse(fs.readFileSync(path.join(__dirname,'ninth-row-receipt.json'),'utf8'))
const W='-+-++--+++--++--++-+++--++',u=17n,v=20n
if(W.slice(0,9)!==prior.record_row.slice(0,9)||W[9]===prior.record_row[9]||prior.unextendable_prefix!==prior.record_row.slice(0,10))throw Error('record comparison')
for(const {center_milli:[x,y],radius_milli:d} of prior.leaves)if(x*x+y*y>=(850-d)**2)throw Error('prior disk exceeds 17/20')
const a=[1n,...[...W].map(x=>x==='+'?1n:-1n)],n=a.length-1
let p=a.map((s,i)=>s*u**BigInt(i)*v**BigInt(n-i)).reverse()
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const z=a%b;a=b;b=z}return a}
let steps=0,maxdigits=0
while(p.length>1){const n=p.length-1
 if(p[n]*p[n]<=p[0]*p[0])throw Error('Schur inequality')
 const q=[]
 for(let i=1;i<=n;i++)q.push(p[n]*p[i]-p[0]*p[n-i])
 const g=q.reduce(gcd,0n);if(!g)throw Error('zero reduction')
 p=q.map(t=>t/g);maxdigits=Math.max(maxdigits,...p.map(t=>(t<0n?-t:t).toString().length));steps++
}
if(!p[0])throw Error('zero terminal')
console.log(JSON.stringify({period:a.length,period_block:'+'+W,radius:'17/20',matching_initial_nonconstant_signs:9,schur_steps:steps,largest_primitive_coefficient_digits:maxdigits,ten_sign_disks_inside_radius:prior.leaves.length},null,2))
