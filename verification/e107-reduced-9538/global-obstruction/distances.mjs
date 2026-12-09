import fs from 'node:fs'
import crypto from 'node:crypto'
const D=Number(process.argv[2])
if(!Number.isInteger(D)||D<0||D>20)throw Error('nonnegative depth at most twenty')
const text=fs.readFileSync(new URL('./formula.mjs',import.meta.url),'utf8').replace('const n=16,','const n=15,')
const {encode16:generate}=await import('data:text/javascript;base64,'+Buffer.from(text).toString('base64'))
const {clauses,ids}=generate()
const key=(name,...xs)=>name+xs.join(',')
const val=(name,...xs)=>{const n=ids.get(key(name,...xs));if(!n)throw Error(name);return n}
const aux=(name,...xs)=>{const k=key(name,...xs);if(!ids.has(k))ids.set(k,ids.size+1);return ids.get(k)}
const R=(i,b,c)=>aux('layer',i,b,c)
const seed=[]
for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++){
 if(b>=a+2)clauses.push([-val('u',a,b,c),-R(D,b,c)])
 if(b>=a+3){const z=val('z',a,b,c);seed.push(z);clauses.push([-z,R(0,b,c)])}
}
clauses.push(seed)
for(let i=0;i<D;i++)for(let a=0;a<15;a++){
 const flag2=aux('two',i,a),flag3=aux('three',i,a)
 for(let b=a+1;b<15;b++){
  clauses.push([-R(i,a,b),R(i+1,a,b)],[-R(i,a,b),flag2])
  for(let c=b+1;c<15;c++){
   const s=val('o',a,b,c)
   clauses.push([-s,-R(i,b,c),R(i+1,a,c)],[-s,-R(i,a,c),R(i+1,a,b)])
   clauses.push([s,-R(i,a,b),R(i+1,a,c)],[s,-R(i,a,c),R(i+1,b,c)])
   clauses.push([-s,-R(i,b,c),flag3],[-flag3,s,R(i+1,b,c)])
   if(b>=a+2)clauses.push([-flag2,-val('v',a,b,c),R(i+1,b,c)])
  }
 }
}
const label='depth'+D,n=Math.max(1925,ids.size)
const data='p cnf '+n+' '+clauses.length+'\n'+clauses.map(r=>r.join(' ')+' 0').join('\n')+'\n'
const meta={depth:D,variables:n,active_variables:ids.size,clauses:clauses.length,bytes:Buffer.byteLength(data),sha256:crypto.createHash('sha256').update(data).digest('hex')}
fs.writeFileSync(label+'.cnf',data);fs.writeFileSync(label+'-input.json',JSON.stringify(meta,null,2)+'\n')
const inp=JSON.parse(fs.readFileSync('inputs.json','utf8'));inp.formulas[label]=meta;fs.writeFileSync('inputs.json',JSON.stringify(inp,null,2)+'\n')
console.log(meta)
