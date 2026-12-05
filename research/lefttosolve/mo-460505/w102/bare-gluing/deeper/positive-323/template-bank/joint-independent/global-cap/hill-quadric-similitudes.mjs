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

function classifySimilitudes(G){
 const D=Array.from({length:729},(_,x)=>Array.from({length:6},(_,i)=>Math.floor(x/3**(5-i))%3)),enc=q=>q.reduce((s,v)=>3*s+v,0),neg=D.map(a=>enc(a.map(x=>(3-x)%3))),rep=x=>Math.min(x,neg[x]),weight=x=>D[x].filter(v=>v).length;
 const Q=G.pg.filter(v=>weight(v)%3===0),ix=new Map(Q.map((v,i)=>[v,i])),B=Q.map((_,i)=>1n<<BigInt(i)),L=new Set,add=(x,y,a)=>rep(enc(D[x].map((v,i)=>(v+a*D[y][i])%3)));
 for(let j=0;j<Q.length;j++)for(let i=0;i<j;i++){const u=add(Q[i],Q[j],1),v=add(Q[i],Q[j],2);if(!ix.has(u))continue;if(!ix.has(v))throw Error('Incomplete isotropic line');L.add(B[i]|B[j]|B[ix.get(u)]|B[ix.get(v)]);}
 const all=G.pg.filter(v=>weight(v)%3).map(u=>Q.map(x=>{const dot=D[x].reduce((s,c,i)=>s+c*D[u][i],0),k=dot*weight(u)%3;return ix.get(rep(enc(D[x].map((c,i)=>(c+k*D[u][i])%3))));}));
 all.push(Q.map(x=>{const row=[];for(let i=0;i<6;i+=2)row.push((D[x][i]+D[x][i+1])%3,(D[x][i]+2*D[x][i+1])%3);return ix.get(rep(enc(row)));}));
 if(all.some(p=>p.length!==112||new Set(p).size!==112||p.includes(undefined)))throw Error('Invalid projective maps');
 const pool=[0,1,2,3,6,8,12,18,29,49,67,98,132,159,207,251,252].map(i=>all[i]),K=G.cap.reduce((s,v)=>s|B[ix.get(v)],0n),queue=[K],seen=new Set(queue),orbit=[],hist={},pass=[];
 const move=(v,p)=>v.reduce((s,i)=>s|B[p[i]],0n);
 for(const T of queue){
  const V=Q.map((_,i)=>i).filter(i=>!!(B[i]&T)),inside=V.filter(i=>!!(B[i]&K)).length;orbit.push(V);
  hist[inside]=(hist[inside]||0)+1;
  if([...L].every(l=>((K^T)&l)!==l))pass.push({intersection:inside,second_cap:V.map(i=>Q[i])});
  for(const p of pool){const t=move(V,p);if(!seen.has(t)){seen.add(t);queue.push(t);}}
 }
 for(const v of orbit)for(const p of all)if(!seen.has(move(v,p)))throw Error('Closure under all similarities failed');
 const A=G.cap.map(x=>{const a=[];for(let i=0;i<6;i++)for(let j=i;j<6;j++)a.push(D[x][i]*D[x][j]%3);return a;});
 let rank=0;for(let c=0;c<21;c++){const j=A.findIndex((a,i)=>i>=rank&&a[c]);if(j<0)continue;[A[rank],A[j]]=[A[j],A[rank]];
 if(A[rank][c]===2)A[rank]=A[rank].map(x=>2*x%3);for(let i=0;i<A.length;i++)if(i!==rank&&A[i][c]){const k=3-A[i][c];A[i]=A[i].map((a,j)=>(a+k*A[rank][j])%3);}rank++;}
 if(rank!==20||Q.length!==112||L.size!==280||queue.length!==648||pass.length!==43||pass.some(x=>x.intersection!==56&&x.intersection!==40))throw Error('Unexpected final model');
 return {unique_quadratic_equation_dimension:21-rank,elliptic_quadric_points:Q.length,totally_isotropic_projective_lines:L.size,anisotropic_projective_reflections:all.length-1,nonsquare_similitudes:1,
 quotient_caps_in_orthogonal_similitude_orbit:queue.length,verified_closed_under_every_generator:true,cap_intersection_histogram:hist,possible_pairs_after_four_fibre_line_test:pass,all_positive_cases_previously_excluded:true,ambient_solution:false};
}
const [out]=process.argv.slice(2);if(!out)throw Error('Usage: node hill-quadric-similitudes.mjs OUTPUT');const r=classifySimilitudes(hillGeometry());writeFileSync(out,JSON.stringify(r)+'\n');console.log(JSON.stringify(r.cap_intersection_histogram));
