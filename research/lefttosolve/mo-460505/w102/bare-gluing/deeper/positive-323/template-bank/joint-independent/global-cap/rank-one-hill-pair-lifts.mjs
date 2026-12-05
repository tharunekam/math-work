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
 return [...new Set([1,3,8,36,60,62,80,126,196,245,349].map(i=>autos[i%autos.length]))];
}

function rankOneClasses(G,gens){
 const pg=G.pg,digs=Array.from({length:729},(_,v)=>Array.from({length:6},(_,i)=>Math.floor(v/3**(5-i))%3)),enc=x=>x.reduce((s,z)=>3*s+z,0),neg=digs.map(d=>enc(d.map(x=>(3-x)%3))),rep=x=>Math.min(x,neg[x]),ix=new Map(pg.map((v,i)=>[v,i])),dot=(x,y)=>digs[x].reduce((s,v,i)=>s+v*digs[y][i],0)%3,K=new Set(G.cap);
 const basis=[243,81,27,9,3,1],actions=[],duals=[];for(const gen of gens){
  const act=new Map;G.cap.forEach((r,i)=>act.set(r,G.cap[gen.C[i]]));G.E.forEach((r,i)=>act.set(r,G.E[gen.E[i]]));
  const add=(a,b)=>enc(digs[a].map((x,i)=>(x+digs[b][i])%3)),cols=basis.map(k=>act.get(k));for(let j=1;j<6;j++)if(rep(add(cols[0],cols[j]))!==act.get(basis[0]+basis[j]))cols[j]=neg[cols[j]];
  const signed=pg.map(x=>enc(digs[x].map((_,r)=>digs[x].reduce((s,c,i)=>s+c*digs[cols[i]][r],0)%3)));for(let i=0;i<pg.length;i++)if(rep(signed[i])!==act.get(pg[i]))throw Error('Incorrect lift of a projectivity');
  const right=new Map;for(const f of pg){const u=enc(cols.map(c=>dot(f,c)));right.set(rep(u),u===rep(u)?f:neg[f]);}
  actions.push(signed.map(x=>[ix.get(rep(x)),x===rep(x)?1:2]));duals.push(pg.map(q=>[ix.get(rep(right.get(q))),right.get(q)===rep(right.get(q))?1:2]));
 }
 const seen=new Uint8Array(364*364*2),reps=[];function index(u,v,k){return 2*(364*u+v)+k-1;}
 for(let u=0;u<364;u++)for(let v=0;v<364;v++)for(let k=1;k<=2;k++){
  const i=index(u,v,k);if(seen[i]||(1+k*dot(pg[u],pg[v]))%3===0)continue;
  const Q=[i];seen[i]=1;for(const z of Q){const a=Math.floor(z/728),b=Math.floor(z/2)%364,t=(z&1)+1;for(let j=0;j<gens.length;j++){const [a1,p]=actions[j][a],[b1,r]=duals[j][b],nz=index(a1,b1,t*p*r%3);if(!seen[nz]){seen[nz]=1;Q.push(nz);}}}
  const image=G.cap.map(z=>rep(enc(digs[z].map((x,i)=>(x+k*dot(z,pg[v])*digs[pg[u]][i])%3))));const I=new Set(image),missing=G.cap.filter(x=>!I.has(x)),added=image.filter(x=>!K.has(x));
  reps.push({axis:pg[u],form:pg[v],scalar:k,orbit_size:Q.length,intersection:56-missing.length,holes:missing,out:added});
 }
 return reps;
}
function solveHeights(g,holes,outs){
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
 const mat=eq.map(r=>r.slice()),pivs=[],basis=[],cspan=new Set([0]);
 for(let j=0;j<S.length&&basis.length<6;j++){const x=S[j];if(cspan.has(x))continue;const old=[...cspan];for(const y of old){cspan.add(dep(y,x,1,1));cspan.add(dep(y,x,1,2));}
  const row=new Uint8Array(n);row[j]=1;mat.push(row);basis.push(x);}
 if(basis.length!==6||cspan.size!==729)throw Error('Gauge fixing rank failure');for(let i=0;i<n;i++){
  const k=pivs.length,j=mat.findIndex((s,j)=>j>=k&&s[i]);if(j<0)continue;[mat[k],mat[j]]=[mat[j],mat[k]];
  if(mat[k][i]===2)for(let b=0;b<n;b++)mat[k][b]=mat[k][b]*2%3;
  for(let t=0;t<mat.length;t++)if(t!==k&&mat[t][i]){const a=mat[t][i];for(let b=0;b<n;b++)mat[t][b]=(mat[t][b]+(3-a)*mat[k][b])%3;}
  pivs.push(i);
 }
 const Piv=new Set(pivs),free=Array.from({length:n},(_,j)=>j).filter(i=>!Piv.has(i)),permitted=[];
 if(free.length>8)throw Error('Unbounded height system');for(let j=0;j<3**free.length;j++){const values=new Uint8Array(n);let code=j;for(const v of free){values[v]=code%3;code=Math.floor(code/3);}
  for(let row=0;row<pivs.length;row++){let val=0;for(const c of free)val+=mat[row][c]*values[c];values[pivs[row]]=(3-val%3)%3;}
  const zero=(r)=>r.reduce((t,v,i)=>t+v*values[i],0)%3===0;if(!eq.every(zero))throw Error('Broken linear solution');
  if(neq.some(zero))continue;const cap=[];for(let i=0;i<n;i++){const u=values[i];for(let z=0;z<3;z++)if(F.has(S[i])?z!==u:z===u)cap.push(S[i]*3+z);}
  permitted.push({free_digits_index:j,cap:cap.sort((x,y)=>x-y)});
 }
 return {variables:n,gauge_directions:basis,geometric_equalities:eq.length,geometric_inequalities:neq.length,rank_after_gauge:pivs.length,free_after_gauge:free.length,solutions_tested:3**free.length,permitted,impossible:false};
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

function physical(M,S){
 const t=new Uint16Array(M.V),ss=new Set(S);if(S.length!==112||ss.size!==112)throw Error('Wrong lifted size');for(let j=0;j<S.length;j++)for(let i=0;i<j;i++)for(const x of M.rest(S[j],S[i])){if(ss.has(x))throw Error('Collinear lifted triple');t[x]++;}
 const H=fourCapPlanes(M,S),se={},eh={},sections={};for(const d of M.pg)if(!ss.has(d))se[t[d]]=(se[t[d]]||0)+1;
 for(const h of H.pool){const ex=h.ns.reduce((j,x)=>j+t[x],-108);eh[ex]=(eh[ex]||0)+1;}
 for(const d of M.pg){let n=0;for(const s of S){let x=d,y=s,f=0;while(x&&y){f+=(x%3)*(y%3);x=x/3|0;y=y/3|0;}if(f%3===0)n++;}sections[n]=(sections[n]||0)+1;}
 if(Math.max(...Object.keys(se).map(Number))!==56&&Math.min(...Object.keys(eh).map(Number))<=6)throw Error('Unexcluded cap');return {sections,secants:se,excess:eh,planes:H.pool.length};
}
function run(){
 const G=hillGeometry(),M=seven(),raw=rankOneClasses(G,richHillOrbits(G)),cases=[],sols=[];
 if(raw.length!==60||raw.reduce((a,r)=>a+r.orbit_size,0)!==176540)throw Error('Incomplete elementary-map classification');
 for(const r of raw){const h=solveHeights(G,r.holes,r.out),permitted=h.permitted.map(p=>({gauge_index:p.free_digits_index,cap:p.cap,physical:physical(M,p.cap)}));if(h.free_after_gauge>2)throw Error('Height search unexpectedly large');
 cases.push({axis:r.axis,linear_form:r.form,multiplier:r.scalar,multiplicity:r.orbit_size,base_cap_intersection:r.intersection,
  linear_equalities:h.geometric_equalities,linear_inequalities:h.geometric_inequalities,free_after_gauge:h.free_after_gauge,assignments_tested:h.solutions_tested,admissible_height_representatives:permitted.length});
 for(const p of permitted)sols.push({axis:r.axis,linear_form:r.form,multiplier:r.scalar,...p});
 }
 return {ambient_projective_quotient:'PG(5,3)',total_nonidentity_rank_one_maps:176540,conjugacy_classes_checked:cases.length,total_map_classes_with_consistent_heights:cases.filter(x=>x.admissible_height_representatives).length,physical_cap_representatives:sols.length,
 classes:cases,surviving_cap_representatives:sols,surviving_designs_in_family:0,ambient_solution:false};
}

const [out]=process.argv.slice(2);if(!out)throw Error('Usage: node rank-one-hill-pair-lifts.mjs OUTPUT.json');const r=run();writeFileSync(out,JSON.stringify(r)+'\n');console.log(JSON.stringify([r.total_nonidentity_rank_one_maps,r.conjugacy_classes_checked,r.total_map_classes_with_consistent_heights,r.physical_cap_representatives]));