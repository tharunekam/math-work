import fs from 'node:fs'
import crypto from 'node:crypto'
import {encode16} from './formula.mjs'
const {ids,vars} = encode16()
const O=(a,b,c)=>ids.get('o'+[a,b,c].join(','))
function* tuples(k,lo=0,hi=16,prefix=[]){
 if(k===0){yield prefix;return}
 for(let i=lo;i<=hi-k;i++) yield* tuples(k-1,i+1,hi,[...prefix,i])
}
const seen=new Set(), rows=[], counts={}
function put(family,raw){
 const lits=[...new Set(raw)].sort((a,b)=>Math.abs(a)-Math.abs(b)||a-b)
 if(lits.some(x=>lits.includes(-x)))return
 const key=lits.join(' ')
 if(seen.has(key))return
 seen.add(key);rows.push(lits);counts[family]=(counts[family]??0)+1
}
for(const [a,b,c,d] of tuples(4)){
 const ordered=[O(a,b,c),O(a,b,d),O(a,c,d),O(b,c,d)]
 for(let i=0;i<4;i++){
  const [x,y,z]=ordered.filter((_,j)=>j!==i);put('packet',[-x,y,-z]);put('packet',[x,-y,z])
 }
}
for(const [a,b,c,d,e] of tuples(5)){
 put('noPos',[-O(a,b,c),-O(b,c,d),-O(c,d,e)])
 for(let t=a+1;t<e;t++)put('apart35',[-O(a,t,e),O(a,b,c),O(b,c,d),O(c,d,e)])
}
for(const [a,b,c,d,e,f] of tuples(6))put('noNeg',[O(a,b,c),O(b,c,d),O(c,d,e),O(d,e,f)])
for(let a=0;a<16;a++)for(let e=a+3;e<16;e++){
 const inner=[...tuples(2,a+1,e)]
 for(const [b,c] of inner)for(const [t,u] of inner)put('apart44',[-O(a,b,c),-O(b,c,e),O(a,t,u),O(t,u,e)])
}
for(const l of [O(6,7,8),O(6,7,9),-O(6,8,9),-O(7,8,9)])put('central',[l])
const data='p cnf '+vars+' '+rows.length+'\n'+rows.map(r=>r.join(' ')+' 0').join('\n')+'\n'
const meta={clauses:rows.length,bytes:Buffer.byteLength(data),sha256:crypto.createHash('sha256').update(data).digest('hex'),distinct_orientation_variables:new Set(rows.flat().map(Math.abs)).size,by_family:counts}
if(meta.distinct_orientation_variables!==560||counts.packet!==14560||counts.noPos!==4368||counts.noNeg!==8008||counts.central!==4)throw Error('row counts')
fs.writeFileSync('orientation.cnf',data)
fs.writeFileSync('orientation-input.json',JSON.stringify(meta,null,2)+'\n')
const orig=JSON.parse(fs.readFileSync('inputs.json','utf8'));orig.formulas.orientation=meta
fs.writeFileSync('inputs.json',JSON.stringify(orig,null,2)+'\n')
console.log(meta)
