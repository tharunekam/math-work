// Run with node check_two_shell_transfer.mjs. All mathematical labels use BigInt.
function ensure(ok, msg) { if (!ok) throw new Error(msg); }
function pairs(row) {
  let out=[];
  for (let i=0; i<row.length; i++) for (let j=i+1; j<row.length; j++)
    out.push({v:row[i]+row[j], a:row[i], b:row[j]});
  return out;
}
function tripleAudit(row) {
  const sums=new Set();
  for(let i=0;i<row.length;i++) for(let j=i;j<row.length;j++) for(let k=j;k<row.length;k++) {
    const t=row[i]+row[j]+row[k];
    ensure(!sums.has(t),'triple collision'); sums.add(t);
  }
  return sums.size;
}
function cube(x){return x*x*x}
function choose3(x){return x*(x-1)*(x-2)/6}
function inspect(P,Q,H,s) {
  const A=[...P,...Q], cells=new Map(), early=pairs(P), late=pairs(Q);
  for(const p of early) for(const q of late){
    const key=[q.v-p.v,p.v%s,p.v/(H*s)].join('/');
    if(!cells.has(key)) cells.set(key,[]);
    cells.get(key).push([p,q]);
  }
  const shapes=new Map(); let triples=0,maxCell=0,directSums=0;
  for(const cell of cells.values()) {
    const len=cell.length;
    maxCell=Math.max(maxCell,len);
    const sites=new Set(cell.flatMap(([p,q])=>[p.a,p.b,q.a,q.b]));
    ensure(sites.size===4*len,'shared site in aligned cell');
    if(len<2) continue;
    const labels=cell.flatMap(([p,q])=>[p.v,q.v]); const readout=new Set();
    for(const v of labels) for(const z of A) readout.add(v+z);
    ensure(readout.size===2*len*A.length,'three-factor readout'); directSums+=readout.size;
    cell.sort((a,b)=>a[0].v<b[0].v?-1:1);
    for(let i=0;i<len;i++) for(let j=i+1;j<len;j++) for(let k=j+1;k<len;k++){
      const [p,q]=cell[i];const u=(cell[j][0].v-p.v)/s, v=(cell[k][0].v-p.v)/s;
      ensure(0n<u && u<v && v<H && cell[k][1].v-q.v===s*v,'shape');
      const key=[u,v].join('/');
      if(!shapes.has(key)) shapes.set(key,{left:new Map(),right:new Map(),seen:new Set()});
      const shape=shapes.get(key), tag=[p.v,q.v].join('/');
      ensure(!shape.seen.has(tag),'duplicate correspondence');shape.seen.add(tag);
      for(const [side,o] of [[0,shape.left],[1,shape.right]]){
        const t=[i,j,k].flatMap(a=>[cell[a][side].a,cell[a][side].b]);
        o.set(cell[i][side].v,t);
      }
      triples++;
    }
  }
  let products=0;
  function greedy(occs) {
    const used=new Set(), degrees=new Map();let size=0;
    for(const t of occs.values()){
      for(const z of t) degrees.set(z,(degrees.get(z)||0)+1);
      if(t.some(z=>used.has(z))) continue;
      size++;for(const z of t)used.add(z);
    }
    ensure([...degrees.values()].every(d=>d<=3),'pinned-origin degree');
    ensure(occs.size<=13*size,'matching loss');return size;
  }
  for(const x of shapes.values()) products+=greedy(x.left)*greedy(x.right);
  ensure(169*products>=triples,'matching product');
  const M=early.length*late.length,B=cells.size;
  if(M>=8*B) ensure(BigInt(triples)*192n*BigInt(B)**2n>=cube(BigInt(M)),'energy lower bound');
  return {items:M,cells:B,maxCell,triples,shapeCount:shapes.size,greedyMatchingProductSum:products,directSums};
}
function planted(n) {
  const pow=k=>16n**BigInt(k), T=pow(3*n+2),D=pow(3*n+4),P=[],Q=[];
  for(let j=0;j<n;j++){
    const e=pow(3*j+1),f=pow(3*j+2),v=pow(3*j+3);
    P.push(T+e,T+v-e); Q.push(T+D+f,T+D+v+1n-f);
  }
  return {P,Q,H:pow(3*n+1)};
}
function greedyB3(n) {
  const a=[0n]; let j=0n;
  while(a.length<n) {
    j++;
    try{tripleAudit([...a,j]);a.push(j)}catch(e){if(e.message!=='triple collision') throw e;}
  }
  return a;
}
const ordinary=greedyB3(16),m=planted(8);
const tests=[];
for(const cut of [6,8,10]) for(const s of [1n,2n,5n])
  for(const H of [17n,121n,1700n])
    tests.push(inspect(ordinary.slice(0,cut),ordinary.slice(cut),H,s));
const plantedCheck=inspect(m.P,m.Q,m.H,1n);
ensure(plantedCheck.maxCell>=8 && plantedCheck.triples>=choose3(8),'planted shape');
const output={greedySites:ordinary.length,greedyTriples:tripleAudit(ordinary),ordinarySplitsAndMeshes:tests.length,
  totalItemsScanned:tests.reduce((z,t)=>z+t.items,0)+plantedCheck.items,
  plantedSites:m.P.length+m.Q.length,plantedStrictlySeparated:m.P.every(p=>m.Q.every(q=>q>p)),
  plantedTripleSums:tripleAudit([...m.P,...m.Q]),plantedCheck,
  ordinaryMaxCell:Math.max(...tests.map(x=>x.maxCell)),ordinaryCorrespondences:tests.reduce((z,t)=>z+t.triples,0)};
console.log(JSON.stringify(output,null,2));
