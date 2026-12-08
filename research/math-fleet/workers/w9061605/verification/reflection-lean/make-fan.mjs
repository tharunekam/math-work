import fs from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';

const [polyPath,triPath,outputPath]=process.argv.slice(2);
if (!polyPath || !triPath) throw Error('node verify-face-fan.mjs polytope.json triangulation.json [certificate.json]');
const P=JSON.parse(fs.readFileSync(polyPath)),T=JSON.parse(fs.readFileSync(triPath));
const {vertices:V,constraints:H,scale}=P;
const indices=xs=>Array.from({length:xs.length},(_,i)=>i);
const V10=indices(V[0]);
const bits=(xs)=>xs.reduce((s,i)=>s|(1n<<BigInt(i)),0n);
const mem=(s,i)=>Boolean(s & (1n<<BigInt(i)));
const subset=(a,b)=>(a&b)===a;
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const dot=(a,b)=>a.reduce((s,x,i)=>s+BigInt(x)*BigInt(b[i]),0n);
function rank(matrix) {
  const a=matrix.map(r=>r.map(BigInt)); let k=0;
  for(let j=0;j<a[0].length && k<a.length;j++){
    let i=k; while(i<a.length && a[i][j]===0n)i++;
    if(i===a.length) continue;
    [a[k],a[i]]=[a[i],a[k]];
    for(let l=k+1;l<a.length;l++)if(a[l][j]){
      const q=a[l][j],t=a[k][j];
      for(let h=j;h<a[l].length;h++) a[l][h]=t*a[l][h]-q*a[k][h];
      const d=a[l].reduce(gcd,0n); if(d>1n)a[l]=a[l].map(x=>x/d);
    }
    k++;
  }
  return k;
}
const vals=H.map(r=>V.map(v=>dot(r,v)));
assert(V.every(v=>v.length===7 && v.every(Number.isSafeInteger) && v.reduce((a,b)=>a+b,0)===scale));
assert(H.every(r=>r.length===7 && r.every(Number.isSafeInteger)));
assert(vals.every(r=>r.every(x=>x>=0n)));
assert(V10.every(i=>H.some(r=>r.every((x,j)=>x===Number(i===j)))));
const cut=vals.map(row=>bits(indices(V).filter(i=>row[i]===0n)));
const full=bits(indices(V)), nodes=new Map(), cells=new Set();
let decompositions=0, dualTerms=0, largest=0n;
function decompose(target,vs,facets){
  let residual=vs.map(i=>vals[target][i]),den=1n;
  let coef=facets.map(()=>0n), steps=0;
  while(residual.some(x=>x!==0n)){
    const k=facets.findIndex(r=>vs.every((v,i)=>residual[i]>0n||vals[r][v]===0n));
    assert(k>=0,'dual facet');
    const r=facets[k]; let num,denom;
    for(const [i,v] of vs.entries())if(vals[r][v]>0n && (num===undefined || residual[i]*denom<num*vals[r][v])){num=residual[i];denom=vals[r][v];}
    assert(num>0n && denom>0n);
    const h=gcd(num,denom);num/=h;denom/=h;
    den*=denom; coef=coef.map(x=>x*denom);coef[k]+=num;
    residual=residual.map((x,i)=>x*denom-num*vals[r][vs[i]]);
    const g=coef.reduce(gcd,den);
    if(g>1n){den/=g;coef=coef.map(x=>x/g);residual=residual.map(x=>x/g);}
    assert(residual.every(x=>x>=0n) && ++steps<=vs.length);
  }
  const terms=facets.flatMap((r,i)=>coef[i]===0n?[]:[[r,coef[i].toString()]]);
  for(const v of vs)assert.equal(den*vals[target][v], terms.reduce((s,[f,c])=>s+BigInt(c)*vals[f][v],0n));
  assert(den>0n);
  decompositions++; dualTerms+=terms.length;
  for(const v of [den,...coef])if(v>largest)largest=v;
  return [den.toString(),terms];
}
function get(mask,dim) {
  const key=mask.toString(16);
  if(nodes.has(key)){assert.equal(nodes.get(key).dimension,dim);return nodes.get(key);}
  const vs=indices(V).filter(i=>mem(mask,i));
  assert.equal(rank(vs.map(i=>V[i])),dim+1);
  const node={face:key,dimension:dim,vertices:vs};nodes.set(key,node);
  if(vs.length===dim+1){
    node.opposite=vs.map(v=>{
      const r=vals.findIndex(row=>row[v]>0n && vs.every(i=>i===v || row[i]===0n));
      assert(r>=0,'missing opposite facet');return r;
    });
    return node;
  }
  const byMask=new Map();
  for(let r=0;r<H.length;r++){const f=mask&cut[r];if(f!==0n && f!==mask && !byMask.has(f))byMask.set(f,r);}
  const fs=[...byMask.keys()].filter(f=>![...byMask.keys()].some(g=>f!==g&&subset(f,g))).sort((a,b)=>a<b?-1:a>b?1:0);
  const facets=fs.map(f=>byMask.get(f));
  assert(fs.length>0);
  node.apex=vs.reduce((a,b)=>fs.reduce((s,f)=>s+(Number(mem(f,b))-Number(mem(f,a)))*vs.filter(v=>mem(f,v)).length,0)>0?b:a);
  node.facets=facets;
  node.duals=H.map((_,r)=>decompose(r,vs,facets));
  node.children=fs.flatMap((f,i)=>{
    if(mem(f,node.apex))return [];
    const child=get(f,dim-1);
    assert(vals[facets[i]][node.apex]>0n);
    assert(child.vertices.every(j=>vals[facets[i]][j]===0n));
    return [[facets[i],child.face]];
  });
  assert(node.children.length>0);
  return node;
}
const initial=get(full,6);
function expand(n,chain){
  if(n.opposite){const c=[...chain,...n.vertices].sort((a,b)=>a-b);assert.equal(rank(c.map(i=>V[i])),7);cells.add(c.join(','));return;}
  for(const [r,id] of n.children)expand(nodes.get(id),chain.concat(n.apex));
}
expand(initial,[]);
const archived=T.simplices.map(c=>[...c].sort((a,b)=>a-b).join(','));
assert.equal(T.scale,scale);assert.equal(T.vertexCount,V.length);
assert.equal(archived.length,cells.size);assert.deepEqual([...new Set(archived)].sort(),[...cells].sort());
const proof={version:1,root:initial.face,nodes:[...nodes.values()]};
const bytes=JSON.stringify(proof)+'\n';
if(outputPath)fs.writeFileSync(outputPath,bytes);
console.log(JSON.stringify({guard:'exact rank, all nonnegative duals, simplex opposites, positive-apex children and original cell equality',vertices:V.length,constraints:H.length,scale,faceNodes:nodes.size,leaves:[...nodes.values()].filter(n=>n.opposite).length,rootSimplices:cells.size,dualDecompositions:decompositions,positiveDualTerms:dualTerms,largestInteger:largest.toString(),certificateBytes:Buffer.byteLength(bytes),certificateSHA256:createHash('sha256').update(bytes).digest('hex')}));
