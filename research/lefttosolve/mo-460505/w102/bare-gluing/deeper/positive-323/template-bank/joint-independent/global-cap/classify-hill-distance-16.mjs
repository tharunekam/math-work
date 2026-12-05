import {writeFileSync} from 'node:fs';
function hillGeometry(){
 const tris=new Set(['134','136','145','235','246','125','126','234','356','456']),V=729;
 const tern=x=>Array.from({length:6},(_,i)=>Math.floor(x/3**(5-i))%3),encode=a=>a.reduce((k,x)=>3*k+x,0);
 const digits=Array.from({length:V},(_,i)=>tern(i)),neg=digits.map(a=>encode(a.map(x=>(3-x)%3))),rep=x=>Math.min(x,neg[x]);
 const add=(a,b)=>encode(digits[a].map((x,i)=>(x+digits[b][i])%3));
 const pg=Array.from({length:728},(_,i)=>i+1).filter(x=>x===rep(x)),cap=pg.filter(x=>{const s=digits[x].flatMap((c,i)=>c?[i+1]:[]);return s.length===6?digits[x].filter(x=>x===2).length%2===0:s.length===3&&tris.has(s.join(''));});
 if(cap.length!==56)throw Error('Wrong Hill representation');
 const ix=new Map(cap.map((x,i)=>[x,i])),E=pg.filter(x=>!ix.has(x)),edges=new Map(E.map(x=>[x,[]]));
 for(let j=0;j<56;j++)for(let i=0;i<j;i++)for(const q of [rep(add(cap[i],cap[j])),rep(add(cap[i],neg[cap[j]]))]){if(!edges.has(q))throw Error('Dependence');edges.get(q).push([i,j]);}
 if(E.length!==308||E.some(q=>edges.get(q).length!==10))throw Error('Incorrect secants');
 const parent=Array.from({length:V},(_,i)=>i),root=i=>parent[i]===i?i:parent[i]=root(parent[i]),join=(a,b)=>{parent[root(a)]=root(b);};
 const sign=[],perm=[];for(let b=0;b<32;b++){const v=Array.from({length:6},(_,i)=>(b>>i)&1);if(v.reduce((a,b)=>a+b)%2===0)sign.push(v);}
 function permute(P,rem){if(!rem.length){if([...tris].every(s=>tris.has([...s].map(n=>P[+n-1]+1).sort().join(''))))perm.push(P);return;}for(const c of rem)permute([...P,c],rem.filter(x=>x!==c));}permute([],[0,1,2,3,4,5]);
 for(const permute of perm){const f=a=>rep(encode(permute.map(i=>digits[a][i])));if(!cap.every(x=>ix.has(f(x))))throw Error('Invalid permutation');for(const x of E)join(x,f(x));}
 for(const s of sign){const f=a=>rep(encode(s.map((v,i)=>v?(3-digits[a][i])%3:digits[a][i])));if(!cap.every(x=>ix.has(f(x))))throw Error('Invalid sign');for(const x of E)join(x,f(x));}
 const cls=new Map;for(const q of E){const r=root(q);if(!cls.has(r))cls.set(r,[]);cls.get(r).push(q);}
 return {pg,cap,E,edges,classes:[...cls.values()].map(x=>x.sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]),signed_permutations:sign.length*perm.length};
}
function richHillOrbits(M){
 const pts=M.pg,cap=new Set(M.cap),eix=new Map(M.E.map((p,i)=>[p,i])),pix=new Map(pts.map((p,i)=>[p,i])),cix=new Map(M.cap.map((p,i)=>[p,i]));
 const digs=Array.from({length:729},(_,x)=>Array.from({length:6},(_,i)=>Math.floor(x/3**(5-i))%3)),code=p=>p.reduce((s,v)=>3*s+v,0),neg=digs.map(a=>code(a.map(x=>(3-x)%3))),proj=x=>Math.min(neg[x],x);
 const cells=M.E.length,autos=[],hashes=new Set,register=P=>{const S=M.cap.map(i=>pts[P[pix.get(i)]]);if(S.some(x=>!cap.has(x)))return;
  const rem=M.E.map(i=>pts[P[pix.get(i)]]),sh=S.join(',');if(hashes.has(sh))return;hashes.add(sh);autos.push({C:S.map(v=>cix.get(v)),E:rem.map(v=>eix.get(v))});
 };
 const perms=[];function perm(p,remaining){if(!remaining.length){perms.push(p);return;}for(const v of remaining)perm([...p,v],remaining.filter(x=>x!==v));}perm([],[0,1,2,3,4,5]);
 for(const p of perms){const P=pts.map(x=>pix.get(proj(code(p.map(i=>digs[x][i])))));register(P);}
 for(let k=0;k<32;k++){const P=pts.map(x=>pix.get(proj(code(digs[x].map((v,i)=>k&(1<<i)?(3-v)%3:v)))));register(P);}
 const anis=pts.filter(q=>digs[q].filter(x=>x).length%3),ref=anis.map(q=>{
  const u=digs[q],norm=u.filter(x=>x).length%3;return Uint16Array.from(pts,x=>{const v=digs[x],m=norm*v.reduce((s,t,i)=>s+t*u[i],0)%3;return pix.get(proj(code(v.map((c,i)=>(c+m*u[i])%3))));});
 });
 for(let i=0;i<ref.length;i++)for(let j=0;j<=i;j++){const a=ref[i],b=ref[j];if(M.cap.slice(0,7).some(x=>!cap.has(pts[a[b[pix.get(x)]]])))continue;register(pts.map((_,h)=>a[b[h]]));}
 const orbit=(q,m,aut)=>{const J=M.edges.get(M.E[q]),target=M.edges.get(M.E[aut.E[q]]),index=new Map;for(let i=0;i<10;i++)for(let k=0;k<2;k++)index.set(target[i][k],[i,k]);
  let out=0;for(let i=0;i<10;i++){const [d,k]=index.get(aut.C[J[i][m>>i&1]]);out|=k<<d;}return (aut.E[q]<<10)+out;};
 // Orbit the full (external point, 10-edge transversal) pair set by verified permutation generators.
 const size=M.E.length*1024,seen=new Uint8Array(size),res=[];
 const generators=[...new Set([1,3,8,36,60,62,80,126,196,245,349].map(i=>autos[i%autos.length]))];const transforms=generators.map(a=>M.E.map((q,i)=>{const base=orbit(i,0,a),flips=Array.from({length:10},(_,k)=>base^orbit(i,1<<k,a));return {base,flips};}));
 for(let i=0;i<size;i++)if(!seen[i]){const Q=[i];seen[i]=1;for(const y of Q){const point=y>>10,mask=y&1023;
  for(const data of transforms){const {base,flips}=data[point];let z=base,k=mask;while(k){const b=k&-k;z^=flips[31-Math.clz32(b)];k^=b;}if(!seen[z]){seen[z]=1;Q.push(z);}}
 }res.push({point:M.E[i>>10],transversal:i&1023,orbit_size:Q.length});}
 return {preserving_maps_found:autos.length,verified_generators:generators.length,orbits:res};
}
function hillNear(M,delta,limit=Infinity,chunkStart=0,chunkEnd=1024){
 const h=delta-10,paired=M.E.map(q=>{const mate=new Int8Array(56).fill(-1);for(const [a,b]of M.edges.get(q)){mate[a]=b;mate[b]=a;}return mate;});
 const stats=[],global={calls:0,hypotheses:0,feasible_seed_prefixes:0,open_prefixes:0,reached:false};let witness=null;const evid=new Map;
 for(const cls of M.classes){
  const q=cls[0],pairs=M.edges.get(q),c={representative:q,seed_representatives_for_point:cls.length-1,seed_prefixes:0,calls:0,maximum_screened_eligible:0,open_prefixes:0};stats.push(c);
  for(const mask of cls.slice(1)){
   const hit=new Uint8Array(56);for(let i=0;i<10;i++)hit[pairs[i][(mask>>i)&1]]=1;
   const active=[];for(let i=0;i<M.E.length;i++){
    let missing=0;for(const [a,b]of M.edges.get(M.E[i]))if(!hit[a]&&!hit[b])missing++;
    if(missing<=h)active.push([i,missing]);
   }
   c.maximum_screened_eligible=Math.max(c.maximum_screened_eligible,active.length);c.seed_prefixes++;global.hypotheses++;
   if(active.length<delta)continue;global.feasible_seed_prefixes++;
   function search(a,budget,from){
    c.calls++;global.calls++;if(global.calls>limit)return null;
    let covered=0;for(const s of a)if(!s[1])covered++;if(covered>=delta){witness={q,holes:Array.from(hit).flatMap((v,j)=>v?[M.cap[j]]:[]),accessible:a.filter(x=>!x[1]).map(x=>M.E[x[0]])};evid.set(witness.holes.join(','),witness);return false;}
    if(!budget||a.length<delta)return false;
    // In a subset of size delta the total number of remaining pairs is
    // at least the sum of the delta smallest deficiencies. Each new hole
    // can strike at most one missing pair per external point.
    const loads=new Uint16Array(56),scores=a.map(x=>x[1]).sort((a,b)=>a-b),need=scores.slice(0,delta).reduce((j,v)=>j+v,0);
    for(let x=from;x<56;x++)if(!hit[x])for(const [v,d]of a)if(d&&paired[v][x]>=0&&!hit[paired[v][x]])loads[x]++;
    const upper=Array.from(loads).sort((a,b)=>b-a).slice(0,budget).reduce((j,v)=>j+Math.min(delta,v),0);
    if(upper<need)return false;
    for(let x=from;x<56;x++)if(loads[x]){
     const next=[];for(const [v,d]of a){const mate=paired[v][x],n=d-((mate>=0&&!hit[mate])?1:0);if(n<=budget-1)next.push([v,n]);}
     if(next.length<delta)continue;hit[x]=1;const res=search(next,budget-1,x+1);hit[x]=0;if(res!==false)return res;
    }return false;
   }
   const decided=search(active,h,0);if(decided===true){global.reached=true;return {delta,global,stats,witness};}
   if(decided===null){c.open_prefixes++;global.open_prefixes++;return {delta,global,stats,witness,complete:false};}
  }
 }
 return {delta,global,stats,examples:[...evid.values()],complete:true,chunkStart,chunkEnd};
}
function analyzeHeights(g,holes,outs){
 const E=new Set(holes),Q=new Set(outs),S=[...g.cap,...outs],P=new Set(S),F=new Set(g.cap.filter(x=>!E.has(x))),ix=new Map(S.map((v,j)=>[v,j])),n=S.length;
 const digs=Array.from({length:729},(_,z)=>Array.from({length:6},(_,i)=>Math.floor(z/3**(5-i))%3)),enc=a=>a.reduce((x,y)=>3*x+y,0),neg=digs.map(a=>enc(a.map(y=>(3-y)%3)));
 const dep=(x,y,a,b)=>enc(digs[x].map((v,i)=>(a*v+b*digs[y][i])%3)),eq=[],neq=[],done=new Set,count={};
 for(let j=0;j<S.length;j++)for(let i=0;i<j;i++){const a=S[i],b=S[j],c=dep(a,b,1,1),d=dep(a,b,1,2),L=[a,b,Math.min(c,neg[c]),Math.min(d,neg[d])].sort((a,b)=>a-b),key=L.join(',');if(done.has(key))continue;done.add(key);
 const occ=L.filter(x=>P.has(x)),dbl=occ.filter(x=>F.has(x));let cat=String(dbl.length)+'d'+(occ.length-dbl.length)+'s';count[cat]=(count[cat]||0)+1;
 if(occ.length>3||occ.length+dbl.length>4)return {impossible:true,offending_line:L,counts:count};
 if(occ.length<3)continue;
 const [x,y,z]=occ;let A=0,B=0;for(let u=1;u<=2;u++)for(let v=1;v<=2;v++)if(dep(x,y,u,v)===z){A=u;B=v;}
 if(!A)throw Error('Invalid quotient dependence');const row=new Uint8Array(n);row[ix.get(x)]=A;row[ix.get(y)]=B;row[ix.get(z)]=2;
 (dbl.length?eq:neq).push(row);
 }
 const mat=eq.map(r=>r.slice()),pivs=[];for(let i=0;i<n;i++){
  const k=pivs.length,j=mat.findIndex((s,j)=>j>=k&&s[i]);if(j<0)continue;[mat[k],mat[j]]=[mat[j],mat[k]];
  if(mat[k][i]===2)for(let b=0;b<n;b++)mat[k][b]=mat[k][b]*2%3;
  for(let t=0;t<mat.length;t++)if(t!==k&&mat[t][i]){const a=mat[t][i];for(let b=0;b<n;b++)mat[t][b]=(mat[t][b]+(3-a)*mat[k][b])%3;}
  pivs.push(i);
 }
 return {variables:n,linear_constraints:eq.length,nonlinear_inequalities:neq.length,linear_rank:pivs.length,dimension:n-pivs.length,counts:count,impossible:false};
}
function fourCapPlanes(M,cap){
 const mask=new Uint8Array(M.V),pool=[],counts=new Uint32Array(M.V);for(const x of cap)mask[x]=1;
 let tris=0;for(let c=2;c<cap.length;c++)for(let b=1;b<c;b++)for(let a=0;a<b;a++){
  const x=cap[a],y=cap[b],z=cap[c],L=[x,y,...M.rest(x,y)],H=[...L,z,...L.flatMap(p=>M.rest(p,z))];
  if(new Set(H).size!==13)throw Error('Unexpected collinearity');
  const S=H.filter(r=>mask[r]);if(S.length>4)throw Error('Four-cap bound broken');if(S.length!==4)continue;tris++;
  S.sort((i,j)=>i-j);if(S[0]!==x||S[1]!==y||S[2]!==z)continue;
  H.sort((i,j)=>i-j);const ns=H.filter(r=>!mask[r]);pool.push({H,ns,ss:S});
  for(const r of ns)counts[r]++;
 }
 if(tris!==4*pool.length)throw Error('Plane enumeration disagrees by triangles');
 const degree={};for(const v of M.pg)if(!mask[v])degree[counts[v]]=(degree[counts[v]]||0)+1;
 return {pool,counts,degree};
}
function seven(){
 const n=2187,small=Array.from({length:81},(_,x)=>Array.from({length:81},(_,y)=>{let a=x,b=y,s=0,p=1;while(a||b){s+=((a%3+b%3)%3)*p;a=a/3|0;b=b/3|0;p*=3;}return s;}));
 const plus=(a,b)=>small[a%81][b%81]+81*small[a/81|0][b/81|0],neg=Array.from({length:n},(_,i)=>plus(i,i)),rep=neg.map((z,i)=>Math.min(z,i)),pg=Array.from({length:n},(_,i)=>i).filter(i=>i>0&&i===rep[i]);
 return {V:n,pg,rep,neg,rest:(a,b)=>[rep[plus(a,b)],rep[plus(a,neg[b])]]};
}
function auditPattern(g,w){
 const M=seven(),e=new Set(w.holes);
 const cap=g.cap.flatMap(r=>e.has(r)?[M.rep[r*3]]:[M.rep[r*3+1],M.rep[r*3+2]]).concat(w.accessible.map(r=>M.rep[r*3])).sort((a,b)=>a-b);
 if(cap.length!==112||new Set(cap).size!==112)throw Error('This audit requires the 16 singleton exchange');
 const height=analyzeHeights(g,w.holes,w.accessible),t=new Uint16Array(M.V),set=new Set(cap);
 for(let a=0;a<cap.length;a++)for(let b=0;b<a;b++)for(const r of M.rest(cap[a],cap[b])){if(set.has(r))throw Error('Lifting produced collinearity');t[r]++;}
 const H=fourCapPlanes(M,cap),ex=H.pool.reduce((lo,P)=>Math.min(lo,P.ns.reduce((s,r)=>s+t[r],-108)),Infinity);
 return {quotient_root:w.q,missing_double_fibres:w.holes,new_singleton_fibres:w.accessible,heights:height,eligible_planes:H.pool.length,minimum_excess:ex};
}

const [out]=process.argv.slice(2);if(!out)throw Error('Usage: node classify-hill-distance-16.mjs OUTPUT.json');
const G=hillGeometry(),sym=richHillOrbits(G),seeds=new Map;
if(sym.orbits.reduce((n,x)=>n+x.orbit_size,0)!==308*1024)throw Error('Incomplete transversal coverage');
for(const r of sym.orbits){if(!seeds.has(r.point))seeds.set(r.point,[r.point]);seeds.get(r.point).push(r.transversal);}
G.classes=[...seeds.values()];
const census=[],patterns=[];
for(let delta=10;delta<=16;delta++){
 const result=hillNear(G,delta);if(!result.complete||result.global.open_prefixes)throw Error('Unfinished distance '+delta);
 census.push({delta,root_representatives:result.global.hypotheses,complete:true,prefix_nodes:result.global.calls,positive_representatives:result.examples.length});
 for(const w of result.examples){if(delta!==16||w.holes.length!==16||w.accessible.length!==16)throw Error('Unexpected quotient pattern');patterns.push(auditPattern(G,w));}
}
if(patterns.length!==2||patterns.some(p=>p.heights.dimension!==6||p.heights.nonlinear_inequalities!==0||p.minimum_excess!==8||p.eligible_planes!==26380))throw Error('Unexpected physical classification');
writeFileSync(out,JSON.stringify({scope:'all 112-caps with 1 through 16 shorts outside a full Hill cone',positive_translation_designs:0,ambient_solution:false,
verified_symmetries:sym.verified_generators,initial_point_transversal_pairs:308*1024,symmetry_orbit_representatives:sym.orbits,census,patterns})+'\n');
console.log(JSON.stringify({census,physical_cases:patterns.length}));
