import fs from 'node:fs';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
const [polyPath,facePath,outPath]=process.argv.slice(2);
if(!outPath)throw Error('node span-data.mjs polytope.json certificate.json span-data.json');
const P=JSON.parse(fs.readFileSync(polyPath)),F=JSON.parse(fs.readFileSync(facePath));
const dot=(r,v)=>r.reduce((s,x,i)=>s+BigInt(x)*BigInt(v[i]),0n);
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function coordinates(vs){
  const m=vs.length,n=vs[0].length;
  let A=vs.map((r,i)=>r.map(BigInt).concat(vs.map((_,j)=>BigInt(i===j))));
  let lead=[],rank=0,prev=1n;
  for(let k=0;k<n&&rank<m;k++){
    const p=A.findIndex((r,i)=>i>=rank&&r[k]!==0n);if(p<0)continue;
    [A[p],A[rank]]=[A[rank],A[p]];
    const v=A[rank][k];
    for(let i=0;i<m;i++)if(i!==rank){
      const q=A[i][k];
      for(let j=0;j<n+m;j++) if(j!==k){let z=v*A[i][j]-q*A[rank][j];assert(z%prev===0n);A[i][j]=z/prev;}
      A[i][k]=0n;
    }
    lead.push(k);rank++;prev=v;
  }
  const solve=(w)=>{
    assert.equal(rank,m);
    const s=prev>0n?1n:-1n,D=s*prev;
    const c=vs.map((_,j)=>lead.reduce((v,k,i)=>v+s*BigInt(w[k])*A[i][n+j],0n));
    for(let x=0;x<n;x++)assert.equal(D*BigInt(w[x]),vs.reduce((v,r,j)=>v+c[j]*BigInt(r[x]),0n));
    const g=c.reduce(gcd,D);
    return [Number(D/g),c.map(a=>Number(a/g))];
  };
  return {rank,solve};
}
const byId=new Map(F.nodes.map(n=>[n.face,n]));
const bases=new Map(F.nodes.map(n=>{
  const ids=[];for(let v of n.vertices){const a=ids.concat(v);if(coordinates(a.map(i=>P.vertices[i])).rank>a.length-1)ids.push(v);if(ids.length===n.dimension+1)break;}
  assert.equal(ids.length,n.dimension+1);return [n.face,ids];
}));
const root=byId.get(F.root),topBasis=bases.get(F.root).map(i=>P.vertices[i]);
const rootSolver=coordinates(topBasis).solve;
const top=Array.from({length:10},(_,x)=>rootSolver(Array.from({length:10},(_,i)=>Number(i===x))));
let links=0,rows=0,ints=0,max=0;
function record(r){assert(r[0]>0&&Number.isSafeInteger(r[0])&&r[1].every(Number.isSafeInteger));max=Math.max(max,r[0],...r[1].map(Math.abs));rows++;ints+=1+r[1].length;}
top.forEach(record);
const nodes=F.nodes.map(n=>{
  const basis=bases.get(n.face);if(n.opposite){assert.deepEqual(basis,n.vertices);return {face:n.face,basis};}
  const children=n.children.map(([f,key])=>{
    const childBasis=bases.get(key);
    const tuples=[n.apex,...childBasis].map(i=>P.vertices[i]);
    const coeff=coordinates(tuples).solve;
    const cs=basis.map(i=>coeff(P.vertices[i]));cs.forEach(record);
    assert(dot(P.constraints[f],P.vertices[n.apex])>0n);
    assert(childBasis.every(i=>dot(P.constraints[f],P.vertices[i])===0n));
    links++;return [f,key,cs];
  });
  const apexCoords=coordinates(basis.map(i=>P.vertices[i])).solve(P.vertices[n.apex]);record(apexCoords);
  return {face:n.face,basis,apexCoords,children};
});
const packet={version:1,root:F.root,top,nodes},bytes=JSON.stringify(packet)+'\n';
fs.writeFileSync(outPath,bytes);console.log(JSON.stringify({nodes:nodes.length,links,rows,integers:ints,maxAbs:max,outputBytes:Buffer.byteLength(bytes),sha256:createHash('sha256').update(bytes).digest('hex')}));
