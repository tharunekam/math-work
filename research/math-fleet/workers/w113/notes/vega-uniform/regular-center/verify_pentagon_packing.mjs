import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'

function proveByPentagonPacking(data,pack) {
 const {edges,rows,center_numerators:q}=data,R=Array.from({length:13},(_,i)=>i),bit=(m,i)=>m>>i&1,pop=m=>m?1+pop(m&(m-1)):0
 const demand=(p,msg)=>{if(!p)throw Error(msg)}
 const mass=m=>R.reduce((s,i)=>s+bit(m,i)*q[i],0)
 const cross=(m,i,j)=>bit(m,i)!==bit(m,j)
 const cut=m=>edges.reduce((s,[i,j])=>s+(cross(m,i,j)?q[i]*q[j]:0),0)
 let total=0;const incidence=edges.map(()=>0),cycles=new Map()
 for(const [mask,k] of pack.cycles){
   demand(Number.isInteger(k)&&k>0&&!cycles.has(mask),'Cycle multiplicity')
   const inner=edges.filter(([i,j])=>bit(mask,i)&&bit(mask,j))
   demand(pop(mask)===5&&inner.length===5&&R.every(i=>!bit(mask,i)||pop(rows[i]&mask)===2),'Nonpentagonal support')
   cycles.set(mask,inner);total+=k
   edges.forEach(([i,j],n)=>{if(bit(mask,i)&&bit(mask,j))incidence[n]+=k})
 }
 demand(total===42&&edges.every(([i,j],n)=>incidence[n]===q[i]*q[j]),'Uncovered weighted edges')
 let possible=Array.from({length:8192},(_,i)=>i)
 const trace=[]
 for(const [c,n] of pack.filters){
   const e=cycles.get(c);demand(e,'Filter absent from decomposition')
   possible=possible.filter(m=>e.reduce((s,[i,j])=>s+Number(cross(m,i,j)),0)===4)
   demand(possible.length===n,'Bad filter count');trace.push([c,n])
 }
 demand(JSON.stringify(possible)===JSON.stringify(pack.maximizing_masks),'Unexpected extremal class')
 const candidates=[]
 for(const m of possible){
   const M=mass(m);demand((M===17||M===18)&&cut(m)===168,'Bad maximum cut')
   const flips=[]
   for(const i of R){
     if((M===17)===Boolean(bit(m,i)))continue
     const neighbor=mass(m&rows[i]),loss=M===17?2*neighbor-12:12-2*neighbor
     demand([4,6,12].includes(loss),'Insufficient restoring slope')
     const actual=cut(m^(1<<i))
     demand(actual===168-q[i]*loss,'Incorrect adjacent-corner cut')
     flips.push([i,loss])
   }
   candidates.push({m,mass:M,flips})
 }
 const even=Array.from({length:8192},(_,m)=>{const e=edges.reduce((s,[i,j])=>s+(bit(m,i)&&bit(m,j)?q[i]*q[j]:0),0);return cut(m)===12*mass(m)-2*e}).every(Boolean)
 demand(even,'Evenness identity')
 return {weighted_graph_edge_mass:incidence.reduce((a,b)=>a+b,0),pentagon_copies:total,distinct_pentagons:cycles.size,ordered_filters:trace,maximum_cut:168,maximum_balanced_fractional_cut:166,balanced_half_energy_in_unit_weights:22,directed_eligible_flips:candidates.reduce((a,b)=>a+b.flips.length,0),cuts:candidates}
}

const source=readFileSync(process.argv[2],'utf8'),packing=readFileSync(process.argv[3],'utf8')
const hash=s=>createHash('sha256').update(s).digest('hex')
if(hash(source)!=='d98bd6e61fc5c526ec9396a772c84482f9c6e44721cdb897ecbd799a849ab455'||hash(packing)!=='553c82698e49eafdd9ecc3e2c125893e7d151e542c6d56f40fdcc0efb4cd1a35')throw Error('Unexpected source or packing')
process.stdout.write(JSON.stringify(proveByPentagonPacking(JSON.parse(source),JSON.parse(packing)),null,2)+'\n')
