#!/usr/bin/env node
import fs from "node:fs";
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
 return {actions,duals};
}
function prepareRankTwo(){
 const G=hillGeometry(),Gen=richHillOrbits(G),{actions,duals}=rankOneClasses(G,Gen),pg=G.pg,all=729;
 const digits=Array.from({length:all},(_,x)=>Array.from({length:6},(_,i)=>Math.floor(x/3**(5-i))%3)),enc=q=>q.reduce((c,v)=>3*c+v,0);
 const add=new Uint16Array(all*all);for(let a=0;a<all;a++)for(let b=0;b<all;b++)add[a*all+b]=(a+b)%3+3*add[Math.floor(a/3)*all+Math.floor(b/3)];
 const plus=(a,b)=>add[a*all+b],neg=Array.from({length:all},(_,x)=>plus(x,x)),rep=x=>Math.min(x,neg[x]),dot=(x,y)=>digits[x].reduce((v,c,i)=>v+c*digits[y][i],0)%3;
 const units=[243,81,27,9,3,1],raw=sets=>sets.map(R=>{const p=new Uint16Array(all);for(const [i,z]of pg.entries()){const [j,k]=R[i],v=k===1?pg[j]:neg[pg[j]];p[z]=v;p[neg[z]]=neg[v];}return p;});
 const V=raw(actions),D=raw(duals),group=[{p:units,d:units}],seen=new Set([units.join(',')]);for(const g of group)for(let k=0;k<Gen.length;k++){
  let p=g.p.map(v=>V[k][v]),d=g.d.map(v=>D[k][v]);if(p[0]>neg[p[0]]){p=p.map(v=>neg[v]);d=d.map(v=>neg[v]);}const key=p.join(',');if(!seen.has(key)){seen.add(key);group.push({p,d});}
 }
 function apply(basis,x){let v=0;for(let j=0;j<6;j++)if(digits[x][j])v=plus(v,digits[x][j]===1?basis[j]:neg[basis[j]]);return v;}
 const lines=[],byPair=new Int16Array(all*all).fill(-1);for(let j=1;j<pg.length;j++)for(let i=0;i<j;i++){const x=pg[i],y=pg[j];if(byPair[x*all+y]>=0)continue;
  const S=[x,y,rep(plus(x,y)),rep(plus(x,neg[y]))].sort((a,b)=>a-b),num=lines.length;for(const u of S)for(const v of S)if(u!==v)byPair[u*all+v]=num;lines.push(S);
 }
 function imageOf(two,g){const u=rep(apply(g,two[0])),v=rep(apply(g,two[1]));return byPair[u*all+v];}
 const span=Array(lines.length).fill(false),orbs=[];
 for(let i=0;i<lines.length;i++)if(!span[i]){const U=lines[i],st=[];for(let k=0;k<group.length;k++){const v=imageOf(U,group[k].p);span[v]=true;if(v===i)st.push(k);}
  const dualSeen=Array(lines.length).fill(false),second=[];for(let j=0;j<lines.length;j++)if(!dualSeen[j]){let stabilizer=0;for(const k of st){const v=imageOf(lines[j],group[k].d);dualSeen[v]=true;if(v===j)stabilizer++;}
   second.push({id:j,multiplicity:group.length/stabilizer});}
  orbs.push({line:i,multiplicity:group.length/st.length,dual:second});
 }
 const adj=Array.from({length:all},()=>[]);for(let j=1;j<G.cap.length;j++)for(let i=0;i<j;i++){const x=G.cap[i],y=G.cap[j],a=rep(plus(x,y)),b=rep(plus(x,neg[y]));adj[a].push(b);adj[b].push(a);}
 const gl=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)if((a*d-b*c)%3!==0)gl.push([a,b,c,d]);
 if(lines.length!==11011||gl.length!==48||orbs.reduce((z,x)=>z+x.multiplicity,0)!==lines.length||orbs.reduce((z,x)=>z+x.dual.reduce((a,y)=>a+y.multiplicity,0),0)!==lines.length**2)throw Error('Bad quotient orbit partition');
 return {G,groupSize:group.length,orbs,lines,adj,gl,digits,neg,rep,plus,dot};
}
function rankTwoReduced(M,par){
 const {G,lines,gl,neg,rep,plus,dot}=M,[ii,u,w,j,weight,nCommon]=par,U=lines[u],W=lines[w],[a,b,c,d]=gl[j],mult=(x,i)=>i===0?0:i===1?x:neg[x];
 const B=new Set(G.cap.map(x=>{const f=dot(x,W[0]),g=dot(x,W[1]);return rep(plus(x,plus(mult(U[0],(a*f+b*g)%3),mult(U[1],(c*f+d*g)%3))));})), K=new Set(G.cap), S=[...new Set([...K,...B])],ix=new Int16Array(729).fill(-1),F=new Set([...K].filter(x=>B.has(x)));
 if(F.size!==nCommon||B.size!==56)throw Error('Image mismatch');if(F.size===56)return {reason:'exact-Hill-cone',nCommon};
 S.forEach((x,i)=>ix[x]=i);const eq=[],ne=[],singletonTriples=[],n=S.length,span=new Set([0]);for(let i=0;i<n&&span.size<729;i++){const x=S[i];if(span.has(x))continue;const cur=[...span];for(const z of cur){span.add(plus(z,x));span.add(plus(z,neg[x]));}const r=new Uint8Array(n);r[i]=1;eq.push(r);}
 for(const line of lines){const occ=line.filter(y=>ix[y]>=0);if(occ.length<=2)continue;if(occ.length>3)throw Error('four singles in input');const [x,y,z]=occ,r=new Uint8Array(n);let k=0;for(const f of [1,2])for(const g of [1,2])if(plus(mult(x,f),mult(y,g))===z){r[ix[x]]=f;r[ix[y]]=g;r[ix[z]]=2;k++;}if(k!==1)throw Error('bad line dependence');if(occ.some(x=>F.has(x)))eq.push(r);else{ne.push(r);singletonTriples.push(occ);}}
 const pivot=[],rr=[];for(const r of eq){for(let i=0;i<n;i++)if(r[i]&&rr[i]){const h=3-r[i];for(let k=i;k<n;k++)r[k]=(r[k]+h*rr[i][k])%3;}const i=r.findIndex(z=>z>0);if(i<0)continue;if(r[i]===2)for(let k=i;k<n;k++)r[k]=r[k]*2%3;rr[i]=r;pivot.push(i);}
 const free=Array.from({length:n},(_,i)=>i).filter(i=>!rr[i]),forms=[],seen=new Set;
 for(const [idx,r] of ne.entries()){for(let i=0;i<n;i++)if(r[i]&&rr[i]){const h=3-r[i];for(let k=i;k<n;k++)r[k]=(r[k]+h*rr[i][k])%3;}const q=Uint8Array.from(free.map(i=>r[i]));let id=q.findIndex(z=>z>0);if(id<0)return {reason:'linear-zero',nCommon,dim:free.length,zero_triple:singletonTriples[idx]};if(q[id]===2)for(let k=id;k<q.length;k++)q[k]=q[k]*2%3;const key=String.fromCharCode(...q);if(!seen.has(key)){seen.add(key);forms.push(q);}}
 return {dim:free.length,nCommon,forms,eq:eq.length,ne:ne.length};
}
function projectiveInequalities(raw){let forms=raw.map(v=>Uint8Array.from(v)),rounds=[];const canonical=r=>{const q=r.findIndex(x=>x);if(q<0)return null;if(r[q]===2)for(let k=q;k<r.length;k++)r[k]=2*r[k]%3;return r;},key=r=>String.fromCharCode(...r);let dim=forms[0]?.length||0;for(;;){const lookup=new Set(forms.map(key)),eqs=new Map;for(let i=0;i<forms.length;i++)for(let j=0;j<i;j++){const x=forms[i],y=forms[j],a=new Uint8Array(dim),b=new Uint8Array(dim);for(let k=0;k<dim;k++){a[k]=(x[k]+y[k])%3;b[k]=(x[k]+2*y[k])%3;}canonical(a);canonical(b);const t=lookup.has(key(a)),v=lookup.has(key(b));if(t&&v)return {reason:'all-four-inequalities',rounds,dim,forms:forms.length,basis_rows:[i,j],other_rows:[forms.findIndex(v=>key(v)===key(a)),forms.findIndex(v=>key(v)===key(b))]};if(t)eqs.set(key(b),b);if(v)eqs.set(key(a),a);}
 if(!eqs.size)return {reason:'no-further-projective-lines',rounds,dim,forms:forms.map(r=>Array.from(r))};
 const rr=[];for(const r of eqs.values()){for(let i=0;i<dim;i++)if(r[i]&&rr[i]){const h=3-r[i];for(let k=i;k<dim;k++)r[k]=(r[k]+h*rr[i][k])%3;}const i=r.findIndex(z=>z);if(i<0)continue;rr[i]=canonical(r);}
 const free=Array.from({length:dim},(_,i)=>i).filter(i=>!rr[i]),next=new Map;rounds.push({dim,forms:forms.length,derived:eqs.size,rank:dim-free.length});for(const r of forms){for(let i=0;i<dim;i++)if(r[i]&&rr[i]){const h=3-r[i];for(let k=i;k<dim;k++)r[k]=(r[k]+h*rr[i][k])%3;}const q=canonical(Uint8Array.from(free,k=>r[k]));if(!q)return {reason:'forced-vanishing',rounds};next.set(key(q),q);}
 forms=[...next.values()];dim=free.length;}}
function classifyRankTwo(M,cases){const counts={},weighted={},results=[];for(const [i,parameters]of cases.entries()){let r=rankTwoReduced(M,parameters);if(!r.reason){const t=projectiveInequalities(r.forms);if(t.reason==='no-further-projective-lines')throw Error('Unclassified height system '+i);r={nCommon:r.nCommon,dim:r.dim,geometric_equalities:r.eq-6,geometric_inequalities:r.ne,...t};}counts[r.reason]=(counts[r.reason]||0)+1;weighted[r.reason]=(weighted[r.reason]||0)+parameters[4];results.push({ordinal:i,parameters,...r});}return {parameter_representatives:cases.length,classification:counts,weighted_invertible_maps:weighted,rows:results};}
const [input,output]=process.argv.slice(2);if(!input||!output)throw Error("Usage: node hill-rank-two-height-check.mjs hill-rank-two-pair-screen.json OUTPUT");
const r=classifyRankTwo(prepareRankTwo(),JSON.parse(fs.readFileSync(input,"utf8")).parameters);fs.writeFileSync(output,JSON.stringify(r)+"\n");console.log(JSON.stringify(r.classification));
