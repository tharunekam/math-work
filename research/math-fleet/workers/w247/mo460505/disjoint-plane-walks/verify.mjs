import assert from 'node:assert/strict'
const points=133n, perPlane=13n, perLine=3n
const linePlanes=(points-perLine)/(perPlane-perLine)
const pointLines=(points-1n)/(perLine-1n)
const localLines=(perPlane-1n)/(perLine-1n)
const pointPlanes=pointLines*linePlanes/localLines
const planes=points*pointPlanes/perPlane
const planeLines=perPlane*localLines/perLine
const lineNeighbors=planeLines*(linePlanes-1n)
const gramRowSum=perPlane*pointPlanes
const hRowSum=lineNeighbors+6n
const cgStar=localLines*(linePlanes-1n)-planeLines
const hgGram=cgStar+6n,hgConstant=planeLines*perPlane
const gramSquareConstant=linePlanes*perPlane**2n
const gramSquareFactor=pointPlanes-linePlanes
const squaredConstant=4n*(hRowSum-hgConstant)+planes-2n*gramRowSum+gramSquareConstant
const squaredGram=-4n*hgGram+gramSquareFactor
assert.equal(squaredConstant,-138n)
assert.equal(squaredGram,-78n)
const degree=2n*hRowSum+planes-gramRowSum
assert.equal(degree,240n)
const gramHalfConstant=linePlanes*perPlane
assert.equal(gramHalfConstant,169n)
let kj=-20n,kg=-52n,uj=1n,vg=-1n
for(let m=1;m<=100;m++){
  assert.equal(kj%2n,0n)
  assert.equal(kg%2n,0n)
  assert.equal((uj+1n)%2n,0n)
  assert.equal((vg+1n)%2n,0n)
  ;[uj,vg]=[kj+degree*uj/2n+gramHalfConstant*vg,kg-13n*vg]
  ;[kj,kg]=[hRowSum*kj+hgConstant*kg,hgGram*kg]
}
const edges=planes*degree/2n
assert.equal(edges%4n,0n)
const n=planes-points
const first=-degree/2n+(points-1n)*13n
const second=planes*degree/4n-(degree/2n)**2n-(points-1n)*13n**2n
assert.deepEqual([n,first,second],[1330n,1596n,51072n])
const p=156n,q=53n
assert.equal(p*(first+20n*n),q*(second+20n*first))
const cube=(2n*p*q-20n*q*q)*second+(40n*p*q-p*p)*first-20n*p*p*n
assert.equal(cube*53n,-41189568n*q*q)
const t=4n*(((degree/2n)**3n-(points-1n)*13n**3n)*q*q+cube),den=3n*q*q
assert.equal(t*53n,46698960n*den)
const rounded=4n*((t+4n*den-1n)/(4n*den))
assert.equal(rounded,881116n)
const exteriorLines=points*pointLines/perLine-planeLines-perPlane*(pointLines-localLines)
const totalMultiplicity=lineNeighbors*(planeLines-1n-perLine*(localLines-1n))
assert.deepEqual([exteriorLines,totalMultiplicity],[2120n,3120n])
const rootShift=138n*degree/2n
const rootMin=4n*(3n*totalMultiplicity-2n*exteriorLines)-rootShift
assert.deepEqual([rootShift,rootMin],[16560n,3920n])
for(let m=0n;m<=4n;m++){
  const surplus=[2n,0n,0n,2n,6n][Number(m)]
  assert.equal(m*m-3n*m+2n,surplus)
}
const globalMin=8n*((planes*rootMin+23n)/24n)
assert.equal(globalMin,1911656n)
for(let c=18;c<=52;c++){
  const a=[[4*c-72,312-6*c,2*c],[312-6*c,288+9*c,240-3*c],[2*c,240-3*c,c]]
  assert.deepEqual(a.map(row=>row.reduce((s,x)=>s+x,0)),[240,840,240])
  const w=[0,1,3]
  assert.equal(a.reduce((s,row,i)=>s+w[i]*row.reduce((u,x,j)=>u+w[j]*x,0),0),1728)
}
const lineCap=36n*planeLines/(perLine*localLines)
assert.equal(lineCap,52n)
const upper=2n*(lineCap-20n), lower=-40n
const center=(upper+lower)/2n, radius=(upper-lower)/2n
const complementNormNumer=degree*planes-degree**2n-26n**2n*(points-1n)
assert.equal(complementNormNumer*11n,1536n*planes)
for(const [intersection,common,min] of [[0n,2n,1996n],[1n,0n,1776n],[3n,20n,1616n]]){
  const piNumer=intersection*planes-gramRowSum
  const d=130n*planes
  const numerator=130n*degree**3n-26n**3n*piNumer
      +center*(d*common-130n*degree**2n-26n**2n*piNumer)
      -radius*130n*complementNormNumer
  const residue=intersection===0n?4n:0n
  assert.equal(8n*((numerator-residue*d+8n*d-1n)/(8n*d))+residue,min)
}
assert.equal((4n*((degree/2n)**3n-132n*13n**3n+upper/2n*second))/3n,4096400n)
assert.equal(first%32n,28n)
console.log('degree 240, edge count 175560, all-length 2-adic walk congruence, spectral lower bound 881116, rooted lower bound 3920, global triangle lower bound 1911656')
