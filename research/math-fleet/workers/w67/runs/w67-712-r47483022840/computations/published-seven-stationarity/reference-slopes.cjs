function slopeHistogram(profiles) {
  const groups=new Map()
  let last=-1,reverse=0,oldPairs=0
  const result=profiles((F,L,orbit,e,score,one,two,three,pop)=>{
    if(last!==F) {
      reverse=0
      for(let j=0;j<20;j++)if(F>>j&1)reverse|=1<<(19-j)
      oldPairs=pop[F&reverse]/2
      last=F
    }
    const p0=oldPairs+pop[reverse&one]+pop[reverse&two]+pop[reverse&three]
    const p2=4*e-score/2,p1=e*(e-1)/2-p0-p2,slope=24*(9*p0-2*p1)
    if(!groups.has(slope))groups.set(slope,{slope,raw:0,labelled:0})
    const row=groups.get(slope);row.raw++;row.labelled+=orbit
  })
  const rows=[...groups.values()].sort((a,b)=>a.slope-b.slope)
  if(rows.reduce((z,a)=>z+a.raw,0)!==13051375||rows.reduce((z,a)=>z+a.labelled,0)!==6328684392)throw Error('slope partition')
  return {raw:result.extensions,labelled:result.labelledExtensions,rows}
}

console.log(JSON.stringify(slopeHistogram(require('../clique-boundary-residues/seven-boundary-profile.cjs').profiles),null,2));
