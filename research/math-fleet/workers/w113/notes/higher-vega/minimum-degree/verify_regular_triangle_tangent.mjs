import assert from 'node:assert/strict';

// The two polynomial endpoints are w=2u-1, with |w| <= 1/1250.
const n = 5;
const types = [];
for (let i = 0; i < n; i++) for (const d of [1,-1])
  types.push([i,(i+d+5)%5,(i+2*d+10)%5]);
const edge = (i,j) => [2,3].includes(Math.abs(i-j));

function tidy(p) {
  while (p.length>1 && p.at(-1)===0n) p.pop();
  return p;
}
function plus(a,b) {
  return tidy(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n)));
}
function times(a,b) {
  const c = Array(a.length+b.length-1).fill(0n);
  a.forEach((x,i)=>b.forEach((y,j)=>{c[i+j]+=x*y;}));
  return tidy(c);
}
function scaling(a,k) { return tidy(a.map(x=>x*k)); }
function det(matrix) {
  const a=matrix.map(r=>r.map(BigInt));
  let sign=1n, prev=1n;
  for(let j=0;j<a.length-1;j++) {
    let i=j;
    while(i<a.length && a[i][j]===0n)i++;
    if(i===a.length)return 0n;
    if(i!==j){[a[i],a[j]]=[a[j],a[i]];sign=-sign;}
    const pivot=a[j][j];
    for(let k=j+1;k<a.length;k++)for(let h=j+1;h<a.length;h++)
      a[k][h]=(pivot*a[k][h]-a[k][j]*a[j][h])/prev;
    prev=pivot;
  }
  return sign*a.at(-1).at(-1);
}
// Newton interpolation on 0,...,d. Values are known to come from a Z[w] determinant.
function interpolate(values) {
  let term=[1n], result=[0n], factorial=1n, diffs=[...values];
  for(let k=0;k<values.length;k++){
    assert(diffs[0]%factorial===0n);
    result=plus(result,scaling(term,diffs[0]/factorial));
    diffs=diffs.slice(1).map((x,i)=>x-diffs[i]);
    term=times(term,[-BigInt(k),1n]);
    factorial*=BigInt(k+1);
  }
  return result;
}
function sideSign(p,side) {
  const q=p.map((a,i)=>side<0 && i%2 ? -a:a);
  const k=q.findIndex(x=>x!==0n);
  if(k<0)return 0;
  const leading=q[k], sign=leading>0n?1n:-1n;
  const R=1250n, degree=q.length-1;
  let upper=0n;
  for(let i=k+1;i<=degree;i++) upper+=(q[i]<0n?-q[i]:q[i])*R**BigInt(degree-i);
  assert(sign*leading*R**BigInt(degree-k)>upper);
  return Number(sign);
}
function hingeRow(type,w) {
  const row=Array(5).fill(0);
  row[type[0]]=row[type[1]]=2;
  row[type[2]]=1+w;
  return row;
}
function values(indices,w) {
  const active=[Array(5).fill(1),...indices.map(j=>hingeRow(types[j],w))];
  const k=active.length;
  const A=k===5?active:[
    ...Array.from({length:5},(_,i)=>[...Array.from({length:5},(_,j)=>+(edge(i,j))),...active.map(r=>r[i])]),
    ...active.map(r=>[...r,...Array(k).fill(0)])
  ];
  const rhs=k===5?[0,...indices.map(()=>-2)]:[...Array(5).fill(0),0,...indices.map(()=>-2)];
  return [det(A),...Array.from({length:5},(_,j)=>det(A.map((r,i)=>r.map((v,k)=>k===j?rhs[i]:v))))];
}
const witnessDen = [5n, 0n, -1n];
const witness = [[0n,2n], [-5n,-3n], [0n,2n], [5n,-3n], [0n,2n]];
const orbit=[];
for(let i=0;i<5;i++)for(const d of [1,-1])
  orbit.push(Array.from({length:5},(_,j)=>witness[(i+d*j+10)%5]));
const report={faces:0,nonsingularSides:0,infeasibleSides:0,positiveSides:0,zeroSides:0};
function check(indices) {
  report.faces++;
  // Each independent active inequality contributes at most two linear entries
  // to a determinant term, since it occurs once as a constraint and once as a multiplier.
  const degree=2*indices.length;
  const samples=Array.from({length:degree+2},(_,w)=>values(indices,w));
  const polys=Array.from({length:6},(_,i)=>interpolate(samples.slice(0,-1).map(a=>a[i])));
  polys.forEach((p,i)=>assert(p.reduceRight((s,x)=>s*BigInt(degree+1)+x,0n)===samples.at(-1)[i]));
  const [den,...x]=polys;
  if(den.every(a=>a===0n))return;
  const E=x.reduce((s,a,i)=>plus(s,times(a,x[(i+2)%5])),[0n]);
  const gap=plus(times([5n,0n,-1n],E),scaling(times(den,den),5n));
  const inequalities=types.map(([i,j,k])=>
    plus(plus(scaling(plus(x[i],x[j]),2n),times([1n,1n],x[k])),scaling(den,2n)));
  for(const side of [-1,1]){
    const sd=sideSign(den,side);
    assert(sd!==0);
    report.nonsingularSides++;
    if(inequalities.some(q=>sideSign(q,side)*sd<0)){report.infeasibleSides++;continue;}
    const sg=sideSign(gap,side);
    assert(sg>=0);
    if(sg===0){
      report.zeroSides++;
      const matched=orbit.some(y=>x.every((p,i)=>
        plus(times(p,witnessDen),scaling(times(y[i],den),-1n)).every(a=>a===0n)));
      assert(matched);
    }else report.positiveSides++;
  }
}
function enumerate(active,start){
  check(active);
  if(active.length===4)return;
  for(let j=start;j<types.length;j++)enumerate([...active,j],j+1);
}
enumerate([],0);

// Read back the two signs of the entire rational parameter interval, and verify
// the same attaining vector, including the central value w=0.
assert(plus(witness.reduce(plus,[0n]),[0n]).every(c=>c===0n));
const witnessEnergy = witness.reduce((s,a,i)=>plus(s,times(a,witness[(i+2)%5])),[0n]);
assert(plus(witnessEnergy,scaling(witnessDen,5n)).every(c=>c===0n));
for (const [i,j,k] of types) {
  const slack=plus(plus(scaling(plus(witness[i],witness[j]),2n),
                        times([1n,1n],witness[k])),scaling(witnessDen,2n));
  assert(slack[0]>=0n && sideSign(slack,-1)>=0 && sideSign(slack,1)>=0);
}
const cycleEdges=[];
for(let i=1;i<orbit.length;i++)for(let j=0;j<i;j++){
  const delta=orbit[i].map((p,k)=>plus(p,scaling(orbit[j][k],-1n)));
  const energy=delta.reduce((s,p,k)=>plus(s,times(p,delta[(k+2)%5])),[0n]);
  if(energy.every(a=>a===0n)) cycleEdges.push([j,i]);
  else assert(sideSign(energy,-1)<0 && sideSign(energy,1)<0 && energy[0]<0n);
}
const cycle=[0,3,2,1,4,9,6,7,8,5];
assert(cycleEdges.length===10 && new Set(cycle).size===10);
for(let k=0;k<10;k++){
  const a=cycle[k], b=cycle[(k+1)%10];
  assert(cycleEdges.some(([i,j])=>i===Math.min(a,b)&&j===Math.max(a,b)));
}
report.equalityCycle=cycle;
report.witness = 'E=-5/(5-w^2), w=2u-1';
console.log(JSON.stringify(report,null,2));
