"use strict";
const assert = require("node:assert/strict");
const pop = x => {
  let s = 0;
  while (x) { x &= x - 1; s++; }
  return s;
};
function profilePair(u,v) {
  const n=u.length;
  const l=[],r=[];
  for(let k=0;k<n;k++) {
    if(u[k]&&v[k]) l.push(k);
    if(u[k]&&v[k+1]) r.push(k);
  }
  let full=0, empty=0;
  for(let k=0;k<n;k++) for(let j=k;j<n;j++) {
    const total=u[k]+v[k]+u[j]+v[j+1];
    if(total===4) full++;
    if(total===0) empty++;
  }
  let best=Infinity,cut=-2;
  for(let c=-1;c<n;c++) {
    const cost=l.filter(k=>k<=c).length+r.filter(k=>k>c).length;
    if(cost<best) { best=cost; cut=c; }
  }
  let holes=0;
  for(let k=0;k<n;k++) if(!u[k]&&!v[k+(k>cut)]) holes++;
  const su=u.reduce((a,b)=>a+b,0),sv=v.reduce((a,b)=>a+b,0);
  assert.equal(holes,n-su-sv+v[cut+1]+best);
  assert.ok(best*(best+1)<=2*full);
  assert.ok(2*empty<=(n+1-v[cut+1])*holes);
  return [empty,full];
}
function choose(n,k) {
  let a=1;
  for(let i=1;i<=k;i++) a=a*(n-i+1)/i;
  return a;
}
function verifyCube(rows) {
  const m=rows.length,N=2**m,cell=(x,i)=>{
    const l=pop(x&((1<<i)-1)),r=pop(x>>>(i+1));
    return rows[l+r][l];
  };
  let edges=0,faces=0,full=0,empty=0;
  for(let x=0;x<N;x++) for(let i=0;i<m;i++) if(!(x&(1<<i))) {
    edges+=cell(x,i);
    for(let j=i+1;j<m;j++) if(!(x&(1<<j))) {
      const v=cell(x,i)+cell(x,j)+cell(x^(1<<i),j)+cell(x^(1<<j),i);
      faces++; full+=+(v===4); empty+=+(v===0);
    }
  }
  let expectedEdges=0,expectedFull=0,expectedEmpty=0;
  for(let t=0;t<m;t++) {
    const count=rows[t].reduce((a,b)=>a+b,0);
    expectedEdges+=choose(m,t+1)*count;
    if(t===m-1) continue;
    const [e,f]=profilePair(rows[t],rows[t+1]);
    expectedFull+=choose(m,t+2)*f; expectedEmpty+=choose(m,t+2)*e;
  }
  assert.equal(edges,expectedEdges); assert.equal(full,expectedFull);
  assert.equal(empty,expectedEmpty); assert.equal(faces,choose(m,2)*2**(m-2));
  const den=BigInt((m-1)*2**(m-1)),num=BigInt(2*(2**(m-1)-1));
  const lhs=den*BigInt((m-1)*edges+2*empty-2*faces)-2n*num*BigInt(faces);
  assert.ok(lhs<=0n || lhs*lhs<=4n*den*(den+num)*BigInt(faces)*BigInt(full));
  return full===0;
}
const result={adjacentRowPairs:0,orderedCubes:[],perturbations:0};
for(let n=1;n<=7;n++) for(let a=0;a<2**n;a++) for(let b=0;b<2**(n+1);b++) {
  const row=(m,mask)=>Array.from({length:m},(_,k)=>(mask>>>k)&1);
  profilePair(row(n,a),row(n+1,b)); result.adjacentRowPairs++;
}
let word=0x57f185;
function random(){word^=word<<13;word^=word>>>17;word^=word<<5;return word>>>0;}
for(let m=2;m<=9;m++){
  const exhaustive=m<=5, cases=exhaustive?2**(m*(m+1)/2):128;
  let squareFree=0;
  for(let c=0;c<cases;c++){
    let ptr=0;
    const rows=Array.from({length:m},(_,t)=>Array.from({length:t+1},()=>exhaustive?(c>>>ptr++)&1:random()&1));
    squareFree+=+verifyCube(rows);
  }
  result.orderedCubes.push({m,exhaustive,cases,squareFree});
}
// Every Q3 graph, compared with its best ordered count approximation in this chart.
const m=3,N=8,allEdges=m*N/2;
const cells=Array.from({length:m*(m+1)/2},()=>[]);
let eid=0;
const id=Array.from({length:m},()=>Array(N).fill(-1));
for(let x=0;x<N;x++) for(let i=0;i<m;i++) if(!(x&(1<<i))){
  id[i][x]=eid;
  const l=pop(x&((1<<i)-1)),t=pop(x);
  cells[t*(t+1)/2+l].push(eid++);
}
const faces=[];
for(let x=0;x<N;x++)for(let i=0;i<m;i++)if(!(x&(1<<i)))
  for(let j=i+1;j<m;j++)if(!(x&(1<<j)))
    faces.push([id[i][x],id[j][x],id[j][x^(1<<i)],id[i][x^(1<<j)]]);
for(let mask=0;mask<2**allEdges;mask++){
  const counts=faces.map(f=>f.reduce((z,j)=>z+((mask>>>j)&1),0));
  if(counts.includes(4))continue;
  const E=pop(mask),V=counts.filter(q=>q===0).length;
  let edits=0;
  for(const c of cells){
    const ones=c.reduce((z,j)=>z+((mask>>>j)&1),0);
    edits+=Math.min(ones,c.length-ones);
  }
  // For m=3, alpha=3/4. Clear the denominator in the robust inequality.
  const twice=2*E+2*V-21-6*edits;
  assert.ok(twice<=0 || twice*twice<=84*edits);
  result.perturbations++;
}
result.frontierGraphs=0;
for(let m=2;m<=12;m++) for(let num=0;num<=4;num++){
  const rows=Array.from({length:m},(_,t)=>Array.from({length:t+1},(_,k)=>+(k%2===0 && 4*k<=num*(t+1))));
  assert.ok(verifyCube(rows)); result.frontierGraphs++;
}
process.stdout.write(JSON.stringify(result,null,2)+"\n");
