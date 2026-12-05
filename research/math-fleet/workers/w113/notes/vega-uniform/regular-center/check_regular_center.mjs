import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'

function certifyCenter(source) {
  const fail = (ok, msg) => { if (!ok) throw Error(msg) }
  const block = source.match(/def rowMask[\s\S]*?\| _ => 0/)[0]
  const rows = [...block.matchAll(/\| (\d+) => (\d+)/g)].map((m,i) => {
    fail(Number(m[1]) === i, 'Out-of-order registered row')
    return Number(m[2])
  })
  const n = rows.length
  fail(n === 13, 'Original dimension')
  const range = Array.from({length:n},(_,i)=>i)
  const bit = (mask,v) => (mask >> v) & 1
  const dot = (a,b) => a.reduce((v,x,i)=>v+x*b[i],0)
  const dotMask = (m,w) => range.reduce((v,i)=>v+bit(m,i)*w[i],0)
  const edge = (i,j) => bit(rows[i],j)
  const edges = range.flatMap(i => range.filter(j => i<j && edge(i,j)).map(j=>[i,j]))
  fail(range.every(i => !edge(i,i) && range.every(j=>edge(i,j)===edge(j,i))), 'Simple graph')
  const masks = Array.from({length:2**n},(_,i)=>i)
  const independent = masks.filter(m => range.every(i => !bit(m,i) || (rows[i]&m)===0))
  const maximal = independent.filter(m=>!independent.some(t=>t!==m && (m&t)===m))
  const unit=range.map(()=>1)
  const largest=independent.filter(m=>dotMask(m,unit)===5)
  const q=[1,3,3,1,3,4,4,3,4,4,3,1,1]
  fail(dot(q,unit)===35 && rows.every(m=>dotMask(m,q)===12),'Regularity')
  const maximizers=independent.filter(m=>dotMask(m,q)===12)
  fail(independent.every(m=>dotMask(m,q)<=12) && maximizers.length===n && rows.every(m=>maximizers.includes(m)),'Independent maximum set')
  function determinant(input) {
    const a=input.map(row=>row.slice())
    let divisor=1n,sign=1n
    for(let k=0;k<a.length-1;k++) {
      let pivot=k
      while(pivot<a.length && a[pivot][k]===0n) pivot++
      if(pivot===a.length) return 0n
      if(pivot!==k) { [a[pivot],a[k]]=[a[k],a[pivot]];sign=-sign }
      for(let i=k+1;i<a.length;i++) for(let j=k+1;j<a.length;j++) {
        const v=a[k][k]*a[i][j]-a[i][k]*a[k][j]
        fail(v%divisor===0n,'Nonintegral Bareiss elimination')
        a[i][j]=v/divisor
      }
      divisor=a[k][k]
    }
    return sign*a.at(-1).at(-1)
  }
  const matrix=range.map(i=>range.map(j=>BigInt(edge(i,j))))
  const det=determinant(matrix)
  fail(det===-12n,'Unexpected original determinant')
  const inverse12=range.map(i=>range.map(j=>Number(-((-1n)**BigInt(i+j))*determinant(matrix.filter((_,h)=>h!==j).map(r=>r.filter((_,h)=>h!==i)))) ))
  fail(range.every(i=>range.every(j=>dotMask(rows[i],range.map(k=>inverse12[k][j]))===12*Number(i===j))), 'Inverse identity')
  const directions=range.map(i=>{
    const num=q.map((v,j)=>v*q[i]-35*inverse12[j][i])
    const norm=num.reduce((s,x)=>s+Math.abs(x),0),den=12*q[i]
    fail(dot(num,unit)===0 && norm<=208*den,'Stability cone')
    return {i,num,den,norm}
  })
  const sharp=directions.filter(x=>x.norm===208*x.den).map(x=>x.i)
  fail(sharp.join(',')==='0,3,11,12','Sharp cone directions')
  const d=directions[0].num.map(v=>v/directions[0].den)
  const end=q.map((v,i)=>32*v+d[i])
  fail(end.every(x=>x>=0) && dot(end,unit)===1120 && independent.every(m=>dotMask(m,end)<=385) && rows.some(m=>dotMask(m,end)===385),'Exact endpoint of sharp segment')
  const freq=range.map(i=>largest.reduce((s,m)=>s+bit(m,i),0))
  fail(largest.length===4 && Math.max(...freq)===2 && independent.every(m=>largest.includes(m)||dotMask(m,unit)<=4),'Uniform comparison')
  const move=range.map(i=>i===4?2:i===10||i===12?-1:0)
  const boundary=move.map(x=>3+x)
  fail(independent.every(m=>dotMask(m,boundary)<=14) && dotMask(312,boundary)===14 && largest.every(m=>dotMask(m,boundary)===14 && dotMask(m,move)===-1) && dotMask(312,move)===2,'Uniform radius')
  let endpointCount=0,minimum=Infinity,winners=[]
  const hist={}
  for(const p of range) for(const mask of masks) {
    if(bit(mask,p)) continue
    const x=q.map((v,i)=>2*v*bit(mask,i))
    x[p]=35-dot(x,unit)
    if(x[p]<0 || x[p]>2*q[p]) continue
    endpointCount++
    const energy=edges.reduce((s,[i,j])=>s+x[i]*x[j],0)
    hist[energy]=(hist[energy]||0)+1
    if(energy<minimum) { minimum=energy; winners=[] }
    if(energy===minimum) winners.push({pivot:p,mask,scaled_half:x})
  }
  fail(endpointCount===10722 && minimum===88 && winners.length===16,'Original endpoint census')
  return {rows,edges,normalized_denominator:35,center_numerators:q,independent_count:independent.length,maximal_independent:maximal,maximum_at_center:maximizers,determinant:Number(det),inverse_times_twelve:inverse12,sharp_stability_directions:directions,sharp_boundary_numerators:end,sharp_boundary_denominator:1120,uniform_largest_masks:largest,uniform_mask_multiplicity:freq,uniform_boundary_39:boundary,uniform_boundary_maximizers:independent.filter(m=>dotMask(m,boundary)===14),endpoint_count:endpointCount,energy_denominator:4900,minimum_numerator:minimum,minimizers:winners,histogram:hist}
}

const source=readFileSync(process.argv[2],'utf8')
const source_sha256=createHash('sha256').update(source).digest('hex')
if(source_sha256 !== '680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b') throw Error('Wrong original guard source')
process.stdout.write(JSON.stringify({source_sha256,...certifyCenter(source)},null,2)+'\n')
