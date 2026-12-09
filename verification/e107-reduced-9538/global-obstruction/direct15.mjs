import fs from 'node:fs'
import crypto from 'node:crypto'
const original=fs.readFileSync(new URL('./formula.mjs',import.meta.url),'utf8')
const variant=original.replace('const n=16,','const n=15,')
if(variant===original)throw Error('unexpected original generator')
const {encode16:generate}=await import('data:text/javascript;base64,'+Buffer.from(variant).toString('base64'))
const {clauses,ids,vars}=generate()
const families={core:clauses.length}
const key=(name,...xs)=>name+xs.join(',')
const get=(name,...xs)=>{const v=ids.get(key(name,...xs));if(!v)throw Error('missing '+key(name,...xs));return v}
function aux(name,...xs){const k=key(name,...xs);if(!ids.has(k))ids.set(k,ids.size+1);return ids.get(k)}
function put(family,...lits){if(!lits.length)throw Error('empty input');clauses.push(lits);families[family]=(families[family]??0)+1}
const R=(b,c)=>aux('reachable',b,c)
const start3=a=>aux('fromPositiveThree',a)
const start2=a=>aux('fromTwo',a)
const seed=[]
for(let a=0;a<15;a++){
 for(let b=a+1;b<15;b++){
  put('twoToFlag',-R(a,b),start2(a))
  for(let c=b+1;c<15;c++){
   const s=get('o',a,b,c)
   put('orderedEdge',-s,-R(b,c),R(a,c))
   put('orderedEdge',-s,-R(a,c),R(a,b))
   put('orderedEdge',s,-R(a,b),R(a,c))
   put('orderedEdge',s,-R(a,c),R(b,c))
   put('threeToFlag',-s,-R(b,c),start3(a))
   put('flagToNegativeThree',-start3(a),s,R(b,c))
   if(b>=a+2){
    put('excludePositiveFour',-get('u',a,b,c),-R(b,c))
    put('flagToNegativeFour',-start2(a),-get('v',a,b,c),R(b,c))
   }
   if(b>=a+3){
    const z=get('z',a,b,c);put('negativeFiveSeed',-z,R(b,c));seed.push(z)
   }
  }
 }
}
put('atLeastOneSeed',...seed)
const n=1925
if(ids.size>n)throw Error('variable bound')
const data='p cnf '+n+' '+clauses.length+'\n'+clauses.map(x=>x.join(' ')+' 0').join('\n')+'\n'
const meta={active_variables:ids.size,original_15_label_variables:vars,clauses:clauses.length,bytes:Buffer.byteLength(data),sha256:crypto.createHash('sha256').update(data).digest('hex'),by_family:families,seed_clause_length:seed.length,meaning:'Reachability-free counterexample to the registered 15-label H2 with its exact three types of directed edge.'}
fs.writeFileSync('direct15.cnf',data);fs.writeFileSync('direct15-input.json',JSON.stringify(meta,null,2)+'\n')
const inputs=JSON.parse(fs.readFileSync('inputs.json','utf8'));inputs.formulas.direct15=meta;fs.writeFileSync('inputs.json',JSON.stringify(inputs,null,2)+'\n')
console.log(meta)
