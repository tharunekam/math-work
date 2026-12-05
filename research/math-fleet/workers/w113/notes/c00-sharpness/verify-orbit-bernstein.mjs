/** Verify the optimum along every induced five-cycle-to-uniform ray on the 13-vertex graph.
 * The policy's six combinatorial counts directly determine its three energy coefficients.
 * Run with Node.js 20 or later. The result is a deterministic JSON certificate.
 */
import { createHash } from 'node:crypto'

function runAudit(hash) {
  const need=(b,msg)=>{if(!b)throw Error(msg)}
  const M=[300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
  const reps=[242,481,482,1264,2226,2465,2466,2849,3248,6433,6434,7312]
  const A=[338,-416,328], B=[0,260,40], C=[338,-286,248], D=[338,-676,588], E=[0,390,-140]
  const N=8192, all=N-1
  function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
  function Q(n,d=1){need(d!==0,'zero denominator');if(d<0){n=-n;d=-d}const g=gcd(Math.abs(n),d);return [n/g,d/g]}
  function cmp(x,y){return x[0]*y[1]-y[0]*x[1]}
  function show(x){return x[1]===1?String(x[0]):x.join('/')}
  const zero=Q(0),one=Q(1),low=Q(13,28),high=Q(13,18)
  function cut(interval,a,b){
    if(!interval)return null
    let [l,r]=interval
    if(b===0)return a>=0?interval:null
    const x=Q(-a,b)
    if(b>0&&cmp(l,x)<0)l=x
    if(b<0&&cmp(r,x)>0)r=x
    return cmp(l,r)<=0?[l,r]:null
  }
  function controls(P,l,r){
    const [a,b,c]=P,[p,q]=l,[m,s]=r
    const result=[a*q*q+b*p*q+c*p*p,2*a*q*s+b*(p*s+m*q)+2*c*p*m,a*s*s+b*m*s+c*m*m]
    need(result.every(Number.isSafeInteger),'control overflow')
    return result
  }
  const pop=new Uint8Array(N),internal=new Uint8Array(N)
  for(let m=1;m<N;m++){
    const bit=m&-m,rest=m^bit,v=31-Math.clz32(bit)
    pop[m]=pop[rest]+1
    internal[m]=internal[rest]+pop[rest&M[v]]
  }
  need(internal[all]===28,'original edge count')
  for(let i=0;i<13;i++)for(let j=0;j<13;j++)need(((M[i]>>j)&1)===((M[j]>>i)&1)&&!(i===j&&(M[i]&(1<<j))),'graph')
  const audits=[]
  for(const H of reps){
    need(pop[H]===5&&internal[H]===5&&M.every((v,i)=>!(H&(1<<i))||pop[v&H]===2),'cycle '+H)
    const pieces=H===1264?[[zero,one,C]]:H===3248||H===7312?[[zero,low,D],[low,high,E],[high,one,B]]:[[zero,high,A],[high,one,B]]
    const stats=pieces.map(()=>({overlaps:0,equalitySomewhere:0,zeroMixed:0,negativeMixed:0,negativeMixedAtInteriorVertex:0,negativeMixedMinChecked:0,minimumCleared:[Infinity,Infinity,Infinity],exactPolicies:[]}))
    let policies=0,feasible=0,nonemptyClosedPoint=0
    const recordLines=[],classes=new Set()
    for(let F=0;F<N;F++){
      const marked=F&H,other=F&(all^H),nh=pop[marked],nl=pop[other],hh=internal[marked],ll=internal[other],hl=internal[F]-hh-ll
      const a=65-26*nh,b=16*nh-10*nl
      for(let pivot=0;pivot<13;pivot++){
        if(F&(1<<pivot))continue
        policies++
        const nearH=pop[marked&M[pivot]],nearL=pop[other&M[pivot]]
        const A0=26*nearH,A1=10*nearL-16*nearH
        const c0=676*hh+a*A0
        const c1=-832*hh+260*hl+b*A0+a*A1
        const c2=256*hh-160*hl+100*ll+b*A1
        const poly=[c0,c1,c2],pvH=(H>>pivot)&1
        const domain=cut(cut([zero,one],a,b),26*pvH-a,10-26*pvH-b)
        const ranges=domain?domain.map(show):null
        recordLines.push(JSON.stringify([F,pivot,ranges,poly])+'\n')
        if(!domain)continue
        feasible++
        if(cmp(...domain)===0)nonemptyClosedPoint++
        classes.add(JSON.stringify([ranges,poly]))
        pieces.forEach(([pL,pR,target],j)=>{
          const l=cmp(domain[0],pL)>=0?domain[0]:pL,r=cmp(domain[1],pR)<=0?domain[1]:pR
          if(cmp(l,r)>0)return
          const delta=poly.map((c,i)=>c-target[i]),s=stats[j],ctrl=controls(delta,l,r)
          s.overlaps++
          for(let i=0;i<3;i++)s.minimumCleared[i]=Math.min(s.minimumCleared[i],ctrl[i])
          need(ctrl[0]>=0&&ctrl[2]>=0,'negative endpoint '+[H,F,pivot,j,delta,l,r])
          if(ctrl[1]===0)s.zeroMixed++
          let tight=ctrl[0]===0||ctrl[2]===0
          if(ctrl[1]<0){
            s.negativeMixed++
            const [u,v,w]=delta
            if(w>0){
              const crit=Q(-v,2*w)
              if(cmp(l,crit)<0&&cmp(crit,r)<0){
                s.negativeMixedAtInteriorVertex++
                const discr=4*u*w-v*v
                need(Number.isSafeInteger(discr)&&discr>=0,'negative interior minimum '+[H,F,pivot,j])
                if(discr===0)tight=true
              }
            }
            s.negativeMixedMinChecked++
          }
          if(tight)s.equalitySomewhere++
          if(delta.every(c=>c===0))s.exactPolicies.push({fullMask:F,pivot,from:l,to:r})
        })
      }
    }
    need(policies===13*4096,'endpoint policy count')
    const policySha=hash(recordLines.join(''))
    if(H===481)need(policySha==='1a989d562701265f31e485a962c1c01c69b0a7cb251043676366b5eae0195422','registered reference digest')
    const output=pieces.map(([l,r,coefficients],j)=>{
      const {exactPolicies,...counts}=stats[j],witnesses=[]
      let at=l
      while(cmp(at,r)<0){
        let best=null
        for(const z of exactPolicies)if(cmp(z.from,at)<=0&&cmp(z.to,at)>0&&(!best||cmp(z.to,best.to)>0))best=z
        need(best!==null,'unattained interval '+[H,j,at])
        witnesses.push({fullMask:best.fullMask,pivot:best.pivot,from:show(best.from),to:show(best.to)})
        at=best.to
      }
      return {interval:[show(l),show(r)],coefficients,...counts,attainingPolicies:exactPolicies.length,cover:witnesses}
    })
    for(let j=1;j<pieces.length;j++){
      const delta=pieces[j][2].map((n,k)=>n-pieces[j-1][2][k]),x=pieces[j][0]
      need(controls(delta,x,x)[0]===0,'discontinuity')
    }
    audits.push({supportMask:H,policies,feasible,pointDomains:nonemptyClosedPoint,distinctPolynomialDomains:classes.size,policyRecordSHA256:policySha,pieces:output})
  }
  const sum=(xs)=>xs.reduce((a,b)=>a+b,0),ps=audits.flatMap(a=>a.pieces)
  return {schema:1,graphMasks:M,halfInCapacityUnits:65,capacityDenominator:130,unorderedEnergyDenominator:16900,perSupportPolicies:53248,numberOfSupports:reps.length,totalPolicies:sum(audits.map(z=>z.policies)),totalFeasible:sum(audits.map(z=>z.feasible)),totalOverlaps:sum(ps.map(z=>z.overlaps)),totalClearedBernsteinControls:3*sum(ps.map(z=>z.overlaps)),totalNegativeMixed:sum(ps.map(z=>z.negativeMixed)),totalNegativeMixedMinChecked:sum(ps.map(z=>z.negativeMixedMinChecked)),supports:audits}
}

function orbitPartition(M,representatives) {
  const n=M.length, all=(1<<n)-1
  const pc=x=>{let k=0;while(x){x&=x-1;k++}return k}
  const adjacent=(i,j)=>(M[i]>>j)&1
  const labels=M.map((m,i)=>[pc(m),...M.map((v,j)=>adjacent(i,j)?pc(v):0).filter(Boolean).sort((a,b)=>a-b)].join(','))
  const order=Array.from({length:n},(_,i)=>i).sort((i,j)=>labels.filter(x=>x===labels[i]).length-labels.filter(x=>x===labels[j]).length||i-j)
  const assigned=Array(n).fill(-1),sym=[]
  function extend(k,used){
    if(k===n){sym.push(assigned.slice());return}
    const x=order[k]
    for(let y=0;y<n;y++){
      if((used>>y)&1||labels[x]!==labels[y])continue
      let valid=true
      for(let p=0;p<k;p++){const j=order[p];if(adjacent(x,j)!==adjacent(y,assigned[j])){valid=false;break}}
      if(valid){assigned[x]=y;extend(k+1,used|(1<<y));assigned[x]=-1}
    }
  }
  extend(0,0)
  const cycles=[]
  for(let H=0;H<=all;H++)if(pc(H)===5&&M.every((m,i)=>!((H>>i)&1)||pc(m&H)===2))cycles.push(H)
  const action=(p,m)=>{let s=0;for(let j=0;j<n;j++)if((m>>j)&1)s|=1<<p[j];return s}
  const classes=representatives.map(rep=>({representative:rep,members:[...new Set(sym.map(p=>action(p,rep)))].sort((a,b)=>a-b)}))
  const cover=classes.flatMap(c=>c.members).sort((a,b)=>a-b)
  if(new Set(cover).size!==cover.length||JSON.stringify(cover)!==JSON.stringify(cycles))throw Error('Incomplete or intersecting support orbits')
  return {graphAutomorphisms:sym.length,inducedFiveCycles:cycles.length,classes}
}

function verifyReport(hash) {
  const report=runAudit(hash)
  const partition=orbitPartition(report.graphMasks,report.supports.map(x=>x.supportMask))
  report.automorphismVerification=partition
  const resultsByMask=new Map(report.supports.map(s=>[s.supportMask,s]))
  const weighted=partition.classes.map(o=>({size:o.members.length,a:resultsByMask.get(o.representative)}))
  report.lawMultiplicities={singlePiece:0,twoPieces:0,threePieces:0}
  const keys=['','singlePiece','twoPieces','threePieces']
  for(const v of weighted)report.lawMultiplicities[keys[v.a.pieces.length]]+=v.size
  report.policiesOnAllSupportsBySymmetry=weighted.reduce((n,x)=>n+x.size*x.a.policies,0)
  report.overlapsOnAllSupportsBySymmetry=weighted.reduce((n,x)=>n+x.size*x.a.pieces.reduce((k,p)=>k+p.overlaps,0),0)
  report.coveredPieceCount=report.supports.reduce((n,s)=>n+s.pieces.length,0)
  report.uniformAndCycleEndpointAgreement=report.supports.every(s=>{
    const first=s.pieces[0].coefficients,last=s.pieces.at(-1).coefficients
    return first[0]===338&&last.reduce((a,b)=>a+b,0)===300
  })
  if(!report.uniformAndCycleEndpointAgreement)throw Error('Endpoint disagreement')
  return report
}

const recordHash = text => createHash('sha256').update(text, 'utf8').digest('hex')
process.stdout.write(JSON.stringify(verifyReport(recordHash),null,2)+'\n')
