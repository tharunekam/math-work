import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const raw=readFileSync(new URL('../polytope.json',import.meta.url));
if(createHash('sha256').update(raw).digest('hex')!=='fe074cc9127f6228ad9d0ebc68a1d7328a1c0e4318b4e79c98a8ebc90da16d07')throw Error('incorrect W160 graph or domain');
const poly=JSON.parse(raw);
function verify(poly, witness, numerator, denominator) {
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
  check(equal(Object.keys(witness).map(Number).sort((a,b)=>a-b),[0,1,2,3]),'all nontrivial subgroups');
  const D=15360n,stats=[];
  for(const [idx,wit]of Object.entries(witness)){
    const sigma=group[Number(idx)], orbs=Number(idx)===0?orbits:[...new Set(sigma.map((j,i)=>[...new Set([i,j])].sort((a,b)=>a-b).join(',')))].map(s=>s.split(',').map(Number));
    check(equal(orbs,wit.orbits),'involution orbits');
    const [num,den]=Number(idx)===3?[BigInt(numerator),BigInt(denominator)]:[1n,16n];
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
      const p=t.policies.map(([a,s])=>{const weight=BigInt(a);check(weight>0n&&s.length===N,'policy');const halves=s.map((code,i)=>{const w=W[i];let h;
        if(Array.isArray(code)){check(code.length===orbs.length&&code.every(Number.isSafeInteger),'orbit quantities');h=w.map((_,j)=>BigInt(code[orbs.findIndex(o=>o.includes(j))]));}
        else{const k=code>>10,mask=code%1024;check(Number.isInteger(code)&&k>=0&&k<orbs.length&&mask>=0&&mask<(1<<orbs.length)&&!(mask>>k&1),'orbit selector');h=w.map((x,j)=>mask>>orbs.findIndex(o=>o.includes(j))&1?x:0n);const L=D/2n-sumB(h),m=BigInt(orbs[k].length);check(L%m===0n,'integral orbit allocation');orbs[k].forEach(j=>h[j]=L/m);}
        check(sumB(h)===D/2n&&h.every((x,j)=>x>=0n&&x<=w[j])&&orbs.every(o=>o.every(j=>h[j]===h[o[0]])),'feasible invariant half');return h});return[weight,halves]});
      const mass=sumB(p.map(k=>k[0]));check(mass>0n,'positive total');
      for(let i=0;i<N;i++)for(let j=0;j<=i;j++){check(den*sumB(p.map(([a,h])=>a*energy(h[i],h[j])))<=num*mass*D*D,'polarized integral certificate');tests++}
      policies+=p.length;ok++;
    }
    blocks.forEach((f,i)=>audit(f.map(j=>v[j]),wit.trees[i]));stats.push({subgroup:Number(idx)===0?'whole':Number(idx),upper_bound:[String(num),String(den)],dimension:N-1,halfspaces:R.length,bases,vertices:v.length,simplices:blocks.length,splits,positive:ok,unresolved,policies,polarized_inequalities:tests});
  }
  return stats;
}

function extremalExample(poly) {
function ok(v,m){if(!v)throw Error(m)}
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const F=(a,b=0n,d=1n)=>{a=BigInt(a);b=BigInt(b);d=BigInt(d);ok(d!==0n,'zero denominator');if(d<0n){a=-a;b=-b;d=-d}const g=gcd(gcd(a,b),d);return [a/g,b/g,d/g]};
const add=(x,y)=>F(x[0]*y[2]+y[0]*x[2],x[1]*y[2]+y[1]*x[2],x[2]*y[2]);
const neg=x=>F(-x[0],-x[1],x[2]),mul=(x,y)=>F(x[0]*y[0]+46n*x[1]*y[1],x[0]*y[1]+x[1]*y[0],x[2]*y[2]);
const minus=(x,y)=>add(x,neg(y)),sg=x=>{const [a,b]=x;if(!b)return a<0n?-1:a>0n?1:0;if(!a)return b>0n?1:-1;if((a>0n)===(b>0n))return a>0n?1:-1;const d=a*a-46n*b*b;return d===0n?0:d>0n?(a>0n?1:-1):(b>0n?1:-1)};
const same=(x,y)=>sg(minus(x,y))===0,sum=a=>a.reduce(add,F(0));
function det(M){if(!M.length)return 1n;return M[0].reduce((v,x,j)=>x===0n?v:v+(j%2?-1n:1n)*x*det(M.slice(1).map(r=>r.filter((_,i)=>i!==j))),0n)}
const O=[[0,1],[2,5],[3,4],[6,7],[8,9]],caps=[F(7,-1),F(-1,1),F(19,-1),F(-1,1),F(6)],C=Array.from({length:10},(_,i)=>O.findIndex(o=>o.includes(i))),W=C.map(j=>caps[j]),E=poly.graphs.find(g=>g.key===735071281600).edges,Q=O.map(()=>O.map(()=>0n));
ok(same(sum(W),F(60))&&poly.constraints.every(r=>sg(sum(r.map((x,i)=>mul(F(x),W[i]))))>=0),'heavy normalized example');for(const [i,j]of E){Q[C[i]][C[j]]++;Q[C[j]][C[i]]++;}
const relation=(i,j)=>E.some(([u,v])=>u===i&&v===j||u===j&&v===i),sigma=C.map((c,i)=>O[c][0]===i?O[c][1]:O[c][0]);ok(C.every((_,i)=>C.every((_,j)=>relation(i,j)===relation(sigma[i],sigma[j]))),'automorphism');
const energy=h=>sum(Q.flatMap((r,i)=>r.map((q,j)=>mul(F(q),mul(h[i],h[j])))));let faces=0,singular=0,feasible=0,attained=0;const target=F(256,-4);
for(let mask=0;mask<243;mask++){faces++;let k=mask,h=O.map(()=>F(0)),free=[];for(let i=0;i<5;i++){const digit=k%3;k=(k-digit)/3;if(digit===1)h[i]=caps[i];else if(digit===2)free.push(i)}const L=minus(F(15),sum(h));if(!free.length){if(sg(L)!==0)continue}else{const M=free.map(i=>[...free.map(j=>Q[i][j]),-1n]);M.push([...free.map(()=>1n),0n]);const D=det(M);if(!D){singular++;continue}const rhs=free.map(i=>neg(sum(Q[i].map((q,j)=>mul(F(q),h[j])))));rhs.push(L);for(const [j,i]of free.entries()){let x=F(0);for(let l=0;l<M.length;l++){const minor=M.filter((_,r)=>r!==l).map(row=>row.filter((_,c)=>c!==j));x=add(x,mul(F(((l+j)%2?-1n:1n)*det(minor),0n,D),rhs[l]))}h[i]=x}}
if(h.some((x,i)=>sg(x)<0||sg(minus(caps[i],x))<0))continue;
ok(same(sum(h),F(15)),'mass');feasible++;const e=energy(h),cmp=sg(minus(e,target));ok(cmp>=0,'lower bound');if(cmp===0)attained++;}
ok(attained>0,'attainment');return{faces,singular,feasible_critical_points:feasible,critical_points_attaining_bound:attained,ordered_energy:'(256-4*sqrt(46))/3600',equivalent:'(64-sqrt(46))/900'};}
const data=JSON.parse(readFileSync(new URL('./certificate.json',import.meta.url)));
const upper=verify(poly,data,635755,10000000);
if(upper.some(r=>r.unresolved))throw Error('unresolved upper region');
console.log(JSON.stringify({lower:extremalExample(poly),upper},null,2));
