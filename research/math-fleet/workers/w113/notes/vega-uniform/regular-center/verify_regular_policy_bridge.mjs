import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'
import {pathToFileURL} from 'node:url'
const sha=s=>createHash('sha256').update(s).digest('hex')

export function audit(center,primitive){
  function table(name,source) {
    const begin=source.indexOf('def '+name+' '),stop=source.indexOf('\ndef ',begin+1)
    if(begin<0||stop<begin)throw Error(name)
    const values=Array.from({length:13})
    for(const [,i,v] of source.slice(begin,stop).matchAll(/\|\s*(\d+)\s*=>\s*(\d+)/g))if(+i<13)values[+i]=+v
    if(values.some(v=>!Number.isInteger(v)))throw Error(name)
    return values
  }
  const q=table('capacity',center),w=table('optimalHalf',center),row=table('rowMask',primitive)
  const edge=(i,j)=>(row[i]>>j)&1,sum=x=>x.reduce((a,b)=>a+b,0)
  const nbs=x=>row.map((_,i)=>sum(x.map((v,j)=>edge(i,j)*v)))
  const energy=x=>{const n=nbs(x);return sum(x.map((v,i)=>v*n[i]))}
  if(sum(q)!==35||sum(w)!==35||energy(w)!==176||w.some((v,i)=>v>2*q[i])||
    nbs(q).some(d=>d!==12)||row.some((_,i)=>edge(i,i)||row.some((_,j)=>edge(i,j)!==edge(j,i))))throw Error('original data')
  const cuts=[]
  for(let m=0;m<8192;m++){
    const f=q.map((v,i)=>v*((m>>i)&1)),n=nbs(f),mass=sum(f)
    const cut=sum(f.map((v,i)=>v*(12-n[i])))
    const direct=sum(f.map((v,i)=>sum(q.map((u,j)=>v*(u-f[j])*edge(i,j)))))
    if(cut!==direct||cut!==12*mass-energy(f))throw Error('binary identity '+m)
    cuts.push({cut,mass,n})
  }
  let chords=0,feasible=0,exceptional=0,min=Infinity,minimizers=0
  for(let m=0;m<8192;m++)for(let p=0;p<13;p++)if(!((m>>p)&1)){
    const a=cuts[m],b=cuts[m+(1<<p)],r=35-2*a.mass,s=12-2*a.n[p];chords++
    if(b.cut!==a.cut+q[p]*s||a.n[p]!==b.n[p])throw Error('pivot chord')
    if(r<0||r>2*q[p])continue
    feasible++
    if((a.cut>166&&!(a.cut===168&&r===1&&s<=-4))||
       (b.cut>166&&!(b.cut===168&&2*q[p]-r===1&&s>=4)))throw Error('exceptional endpoint')
    if(a.cut>166||b.cut>166)exceptional++
    const x=q.map((v,i)=>i===p?r:2*v*((m>>i)&1)),wide=energy(x),twiceCut=2*a.cut+r*s
    if(wide!==840-2*twiceCut||twiceCut>332)throw Error('balanced cut')
    if(wide<min){min=wide;minimizers=0}
    if(wide===min)minimizers++
  }
  if(min!==176||minimizers!==16)throw Error('attainment or multiplicity')
  return {source_regular_center_sha256:sha(center),source_primitive_graph_sha256:sha(primitive),
    original_capacity_numerators:q,original_capacity_denominator:35,row_masks:row,weighted_degrees:nbs(q),
    binary_cuts:8192,exceptional_cut_masks:cuts.flatMap((r,i)=>r.cut>166?[i]:[]),
    all_absent_pivot_insertions:chords,feasible_endpoint_policies:feasible,
    feasible_endpoints_adjacent_to_exceptional_cuts:exceptional,minimizers,minimum_ordered_in_doubled_units:min,
    optimal_half_numerators:w,optimal_half_denominator:70,minimum_unordered_original:'22/1225'}
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const [center,primitive]=process.argv.slice(2)
  console.log(JSON.stringify(audit(readFileSync(center,'utf8'),readFileSync(primitive,'utf8')),null,2))
}
