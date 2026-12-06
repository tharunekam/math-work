import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const poly=readFileSync(new URL('../polytope.json',import.meta.url));
if(createHash('sha256').update(poly).digest('hex')!=='fe074cc9127f6228ad9d0ebc68a1d7328a1c0e4318b4e79c98a8ebc90da16d07')throw Error('original W160 polytope mismatch');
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
const det=input=>{const a=input.map(row=>row.map(BigInt)),n=a.length;let sign=1n,prior=1n;if(!n)return 1n;for(let k=0;k+1<n;k++){if(!a[k][k]){let i=k+1;while(i<n&&!a[i][k])i++;if(i===n)return 0n;[a[k],a[i]]=[a[i],a[k]];sign=-sign;}const p=a[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){const z=a[i][j]*p-a[i][k]*a[k][j];check(z%prior===0n,'Bareiss division');a[i][j]=z/prior;}prior=p;}return sign*a[n-1][n-1];};
  const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
  const sumB=a=>a.reduce((s,x)=>s+x,0n);
  const dotB=(r,v)=>r.reduce((s,x,j)=>s+BigInt(x)*BigInt(v[j]),0n);
  check(equal(Object.keys(witness).map(Number).sort((a,b)=>a-b),[1,2,3]),'all nonidentity automorphisms');
  const D=15360n,bound=D*D/25n,stats=[];
  for(const [idx,wit]of Object.entries(witness)){
    const sigma=group[Number(idx)], orbs=[...new Set(sigma.map((j,i)=>[...new Set([i,j])].sort((a,b)=>a-b).join(',')))].map(s=>s.split(',').map(Number));
    check(equal(orbs,wit.orbits),'involution orbits');
    const N=orbs.length,sz=orbs.map(o=>o.length),R=[...new Map(poly.constraints.map(r=>orbs.map(o=>sum(o.map(i=>r[i])))).map(r=>[String(r),r])).values()];
    const found=new Set();let bases=0;
    function choose(start,left,indices){
      if(left){for(let i=start;i+left<=R.length;i++)choose(i+1,left-1,[...indices,i]);return}
      bases++;const M=indices.map(i=>R[i]),ray=Array.from({length:N},(_,c)=>(c%2?-1n:1n)*det(M.map(r=>r.filter((_,j)=>j!==c))));const den=dotB(sz,ray);
      if(!den||R.some(r=>dotB(ray,r)*den<0n))return;
      const g=ray.reduce(gcd,0n)*(den>0n?1n:-1n);found.add(ray.map(x=>x/g).join(','));
    }
    choose(0,N-1,[]);
    const rat=wit.vertices;
    check(found.size===rat.length&&new Set(rat.map(String)).size===rat.length&&rat.every(r=>found.has(String(r))),'all extreme points');
    const v=rat.map(r=>{const denominator=dotB(sz,r);check(denominator>0n&&D%denominator===0n,'lattice');return sigma.map((_,i)=>BigInt(r[orbs.findIndex(o=>o.includes(i))])*D/denominator)});
    const eq=R.map(r=>rat.map((s,i)=>dotB(r,s)===0n?i:-1).filter(i=>i>=0));
    function pulling(face){if(face.length===1)return [face];const sections=eq.map(r=>face.filter(i=>r.includes(i))).filter(r=>r.length&&r.length<face.length);const maximal=[...new Map(sections.filter(a=>!sections.some(b=>a.length<b.length&&a.every(i=>b.includes(i)))).map(f=>[String(f),f])).values()];return maximal.filter(f=>!f.includes(face[0])).flatMap(pulling).map(f=>[face[0],...f]);}
    const blocks=pulling(v.map((_,i)=>i));
    check(blocks.length===Object.keys(wit.trees).length&&blocks.every(f=>f.length===N),'pulling cells');
    let ok=0,policies=0,tests=0,splits=0,unresolved=0;
    const energy=(h,z)=>sumB(edges.map(([a,b])=>h[a]*z[b]+h[b]*z[a]));
    function audit(W,t){
      if(t?.pending){unresolved++;return;}
      if(t?.children){const [i,j]=t.edge;check(i!==j&&i>=0&&j>=0&&i<N&&j<N&&t.children.length===2,'bisection');
        const z=W[i].map((x,l)=>x+W[j][l]);check(z.every(x=>x%2n===0n),'integral midpoint');const m=z.map(x=>x/2n),l=W.slice(),r=W.slice();l[j]=m;r[i]=m;splits++;audit(l,t.children[0]);audit(r,t.children[1]);return;}
      const p=t.policies.map(([a,s])=>{const weight=BigInt(a);check(weight>0n&&s.length===N,'policy');const halves=s.map((code,i)=>{const k=code>>10,mask=code%1024,w=W[i];check(Number.isInteger(code)&&k>=0&&k<10&&!(mask>>k&1),'code');const h=w.map((x,j)=>mask>>j&1?x:0n);h[k]=D/2n-sumB(h);check(h.every((x,i)=>x>=0n&&x<=w[i]),'feasibility');return h});return[weight,halves]});
      const mass=sumB(p.map(k=>k[0]));check(mass>0n,'positive total');
      for(let i=0;i<N;i++)for(let j=0;j<=i;j++){check(sumB(p.map(([a,h])=>a*energy(h[i],h[j])))<=mass*bound,'polarized integral certificate');tests++}
      policies+=p.length;ok++;
    }
    blocks.forEach((f,i)=>audit(f.map(j=>v[j]),wit.trees[i]));stats.push({involution:Number(idx),dimension:N-1,halfspaces:R.length,bases,vertices:v.length,simplices:blocks.length,splits,positive:ok,unresolved,policies,polarized_inequalities:tests});
  }
  return stats;
}
const rows=verify(JSON.parse(poly),JSON.parse(readFileSync(new URL('./certificates.json',import.meta.url),'utf8')));
console.log(JSON.stringify(rows,null,2));
if(rows.some(r=>r.unresolved))process.exitCode=1;
