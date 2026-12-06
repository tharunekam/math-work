import{readFileSync}from'node:fs';
import{createHash}from'node:crypto';
const bound=readFileSync(new URL('../polytope.json',import.meta.url));
if(createHash('sha256').update(bound).digest('hex')!=='fe074cc9127f6228ad9d0ebc68a1d7328a1c0e4318b4e79c98a8ebc90da16d07')throw Error('original polytope binding');
function verify(poly, witness) {
  function check(ok, why) { if (!ok) throw Error(why); }
  const dot = (u,v) => u.reduce((s,x,i) => s+x*v[i],0);
  const sum = u => u.reduce((s,x) => s+x,0);
  const equal = (x,y) => JSON.stringify(x) === JSON.stringify(y);
  check(poly.target===735071281600,'wrong graph');
  const edges=poly.graphs.find(g=>g.key===poly.target).edges;
  const adj=Array.from({length:10},()=>Array(10).fill(false));
  for (const [i,j] of edges) adj[i][j]=adj[j][i]=true;
  const perm=[],group=[],degree=adj.map(r=>r.filter(Boolean).length);
  function extend() {
    const i=perm.length;
    if(i===10){group.push(perm.slice());return;}
    for(let j=0;j<10;j++) {
      if(perm.includes(j)||degree[i]!==degree[j]||perm.some((l,k)=>adj[k][i]!==adj[l][j]))continue;
      perm.push(j);extend();perm.pop();
    }
  }
  extend();
  const orbits=[...new Set(group[0].map((_,i)=> group.map(p=>p[i]).sort((a,b)=>a-b).filter((v,j,arr)=>!j||v!==arr[j-1]).join(',')))].map(s=>s.split(',').map(Number));
  check(group.length===4&&equal(orbits,[[0,1],[2,3,4,5],[6,7],[8,9]]),'automorphisms');
  const sizes=orbits.map(o=>o.length), restrict=r=>orbits.map(o=>sum(o.map(i=>r[i])));
  const rows=[...new Map(poly.constraints.map(restrict).map(r=>[String(r),r])).values()];
  const det=([x,y,z])=>x[0]*(y[1]*z[2]-y[2]*z[1])-x[1]*(y[0]*z[2]-y[2]*z[0])+x[2]*(y[0]*z[1]-y[1]*z[0]);
  const actual=new Set();let bases=0;
  for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++) {
    bases++;
    const R=[rows[i],rows[j],rows[k]];
    let ray=Array.from({length:4},(_,c)=>(c%2?-1:1)*det(R.map(r=>r.filter((_,l)=>c!==l))));
    let d=dot(ray,sizes);if(!d) continue;
    if(d<0){d=-d;ray=ray.map(x=>-x);}
    if(rows.some(r=>dot(r,ray)<0))continue;
    const v=ray.map(x=>x*40/d);check(v.every(Number.isSafeInteger),'vertex scale');
    actual.add(v.join(','));
  }
  const V=witness.vertices40, fixed=V.map(v=>orbits.map(o=>v[o[0]]));
  check(actual.size===6&&fixed.every(v=>actual.has(String(v)))&&new Set(fixed.map(String)).size===6,'vertices');
  check(V.every((v,j)=>sum(v)===40&&orbits.every((o,i)=>o.every(k=>v[k]===fixed[j][i]))),'lift');
  const facets=rows.map(r=>fixed.map((w,i)=>dot(w,r)===0?i:-1).filter(i=>i>=0));
  const external=facets.filter(a=>a.length>=3&&!a.includes(0)).map(String).sort();
  check(equal(external,['1,2,3,5','2,4,5']),'facets beyond vertex zero');
  const orientation=(a,b,c,d)=>det([b,c,d].map(n=>fixed[n].slice(0,3).map((v,i)=>v-fixed[a][i])));
  check(orientation(0,1,2,3)===48&&orientation(0,1,2,5)===-48&&orientation(0,2,4,5)===-32,'tetrahedron orientations');
  check(equal(witness.tetrahedra.map(t=>t.vertices),[[0,1,2,3],[0,1,2,5],[0,2,4,5]]),'cone decomposition');
  const polar=(u,v)=>edges.reduce((s,[i,j])=>s+u[i]*v[j]+u[j]*v[i],0n);
  const half=(w,code)=>{
    check(Number.isInteger(code)&&code>=0&&code<10240,'selector code');
    const mask=code%1024,pivot=code>>10;
    check(!(mask>>pivot&1),'pivot in mask');
    const h=w.map((v,i)=>(mask>>i&1)?v:0n);
    h[pivot]=40n-h.reduce((s,x)=>s+x,0n);
    check(h.every((x,i)=>x>=0n&&x<=w[i]),'half feasibility');
    return h;
  };
  let leaves=0,policies=0,tests=0;
  function audit(W,t) {
    if(t.children) {
      const [i,j]=t.edge, m=W[i].map((x,k)=>x+W[j][k]);
      check(m.every(x=>x%2n===0n)&&t.children.length===2,'midpoint');
      const s=m.map(x=>x/2n),A=W.slice(),B=W.slice();A[j]=s;B[i]=s;
      audit(A,t.children[0]);audit(B,t.children[1]);return;
    }
    const u=t.policies.map(([m,s])=>[BigInt(m),s.map((c,i)=>half(W[i],c))]);
    check(u.length>0&&u.every(([m,s])=>m>0n&&s.length===4),'policy');
    const weight=u.reduce((z,[m])=>z+m,0n);
    for(let a=0;a<4;a++)for(let b=0;b<=a;b++){
      const cost=u.reduce((s,[m,h])=>s+m*polar(h[a],h[b]),0n);
      check(cost<=weight*256n,'polarized energy bound');tests++;
    }
    leaves++;policies+=u.length;
  }
  for(const t of witness.tetrahedra)audit(t.vertices.map(i=>V[i].map(x=>2n*BigInt(x))),t.tree);
  const w=V[0].map(x=>BigInt(x)*2n),extreme=new Map();
  for(let pivot=0;pivot<10;pivot++)for(let mask=0;mask<1024;mask++){
    if(mask>>pivot&1)continue;
    const h=w.map((v,i)=>mask>>i&1?v:0n);h[pivot]=40n-h.reduce((s,x)=>s+x,0n);
    if(h[pivot]>=0n&&h[pivot]<=w[pivot])extreme.set(String(h),polar(h,h));
  }
  const costs=[...extreme.values()].sort((x,y)=>x<y?-1:x>y?1:0);
  check(costs[0]===256n,'sharp endpoint');
  return {automorphisms:group.length,orbits,restricted_halfspaces:rows.length,enumerated_bases:bases,vertices:V.length,tetrahedra:3,positive_leaves:leaves,policy_rows:policies,inequalities:tests,extreme_halves_at_sharp_vertex:costs.length,min_energy_numerator:String(costs[0]),normalization:6400};
}
const result=verify(JSON.parse(bound),JSON.parse(readFileSync(new URL('./certificate.json',import.meta.url),'utf8')));
console.log(JSON.stringify(result,null,2));
