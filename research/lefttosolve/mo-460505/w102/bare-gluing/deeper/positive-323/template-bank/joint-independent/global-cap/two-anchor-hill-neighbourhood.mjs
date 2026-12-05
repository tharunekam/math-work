import {readFileSync,writeFileSync} from 'node:fs';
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

function makeAnchorModel(G){
 const m=G.E.length,keys=new Map(G.E.map((q,i)=>[q,i])),edges=G.E.map(q=>G.edges.get(q)),lut=new Uint16Array(m*7*256),counts=new Uint8Array(1024);
 for(let i=1;i<1024;i++)counts[i]=counts[i>>1]+(i&1);
 for(let i=0;i<m;i++){const t=new Uint16Array(56);for(let j=0;j<10;j++)for(const d of edges[i][j])t[d]=1<<j;
  for(let z=0;z<7;z++)for(let b=1;b<256;b++){const w=b&-b;lut[(i*7+z)*256+b]=lut[(i*7+z)*256+b-w]|t[8*z+31-Math.clz32(w)];}}
 function hit(i,lo,hi){const a=i*1792;return lut[a+(lo&255)]|lut[a+256+(lo>>>8&255)]|lut[a+512+(lo>>>16&255)]|lut[a+768+(lo>>>24)]|lut[a+1024+(hi&255)]|lut[a+1280+(hi>>>8&255)]|lut[a+1536+(hi>>>16&255)];}
 return {m,keys,edges,counts,hit};
}
function twoAnchorSearch(G,cache,representative,delta){
 const {m,keys,edges,counts,hit}=cache,{point,transversal}=representative,h=delta-10,eq=edges[keys.get(point)],appeared=new Map;
 let lo=0,hi=0;for(let j=0;j<10;j++){const x=eq[j][(transversal>>j)&1];if(x<32)lo|=1<<x;else hi|=1<<(x-32);}
 const viable=[];for(let i=0;i<m;i++){const e=hit(i,lo,hi),missing=10-counts[e];if(missing<=h)viable.push({i,e,missing});}
 viable.sort((u,v)=>u.missing-v.missing||u.i-v.i);let secondSeeds=0,branchChecks=0;
 function test(l,u,can,budget,from){
  branchChecks++;const next=[],unfilled=[];let closed=0;
  for(let j=0;j<can.length;j++){
   const i=can[j],eh=hit(i,l,u),n=10-counts[eh];if(n<=budget){next.push(i);if(n)unfilled.push([i,eh]);else closed++;}
   if(next.length+can.length-j-1<delta)return;
  }
  if(closed>=delta){
   const key=(l>>>0)+','+(u>>>0);if(!appeared.has(key)){
    const holes=G.cap.filter((_,x)=>x<32?l&(1<<x):u&(1<<(x-32))),outside=G.E.filter((_,i)=>hit(i,l,u)===1023);
    appeared.set(key,{holes,accessible:outside});
   }return;
  }
  if(!budget)return;
  // Any minimal set yielding delta accessible points contains only additional
  // points that address some still-deficient matching. Enumerate those indices in increasing order.
  let low=0,high=0;for(const [i,eh]of unfilled){for(let b=(~eh)&1023;b;b&=b-1){const pair=edges[i][31-Math.clz32(b&-b)];for(const x of pair){if(x<32)low|=1<<x;else high|=1<<(x-32);}}}
  for(let x=from;x<56;x++){if(x<32){const b=1<<x;if(low&b)test(l|b,u,next,budget-1,x+1);}else{const b=1<<(x-32);if(high&b)test(l,u|b,next,budget-1,x+1);}}
 }
 for(let z=delta-1;z<viable.length;z++){
  const r=viable[z],prefix=viable.slice(0,z+1).map(u=>u.i),missing=edges[r.i].filter((_,j)=>!(r.e&(1<<j))),extra=h-missing.length;
  function choose(j,l,u){if(j===missing.length){secondSeeds++;test(l,u,prefix,extra,0);return;}
   for(const x of missing[j]){if(x<32)choose(j+1,l|(1<<x),u);else choose(j+1,l,u|(1<<(x-32)));}
  }choose(0,lo,hi);
 }
 return {delta,point,transversal,initial_eligible:viable.length,second_prefixes:secondSeeds,branch_checks:branchChecks,examples:[...appeared.values()]};
}
function calculate(G,R){const k=makeAnchorModel(G),runs=[];for(let d=16;d<=19;d++){
 const roots=R.map(r=>twoAnchorSearch(G,k,r,d)),cases=new Map;for(const r of roots)for(const c of r.examples)cases.set(c.holes.join(','),c);
 if(d===16&&cases.size!==2||d>16&&cases.size)throw Error('Changed Hill neighbourhood outcome');
 runs.push({outside:d,root_representatives:R.length,total_second_transversals:roots.reduce((a,r)=>a+r.second_prefixes,0),total_branch_checks:roots.reduce((a,r)=>a+r.branch_checks,0),unique_labelled_examples:cases.size,
  cases:[...cases.values()],per_representative:roots.map(({examples,...statistics})=>({...statistics,cases:examples.length}))});}
 return {scope:'112-point projective caps on PG(6,3) near any fixed Hill cone',physical_quadric_cases_at_16:2,admitted_quotient_cases_at_17_18_19:0,rooted_model_uses:0,ambient_solution:false,runs};
}
const [initial,out]=process.argv.slice(2);if(!out)throw Error('Usage: node two-anchor-hill-neighbourhood.mjs hill-distance-16.json OUTPUT.json');
const r=JSON.parse(readFileSync(initial,'utf8'));if(r.initial_point_transversal_pairs!==308*1024||r.symmetry_orbit_representatives.reduce((a,b)=>a+b.orbit_size,0)!==308*1024)throw Error('Incorrect symmetry domain');const result=calculate(hillGeometry(),r.symmetry_orbit_representatives);writeFileSync(out,JSON.stringify(result)+'\n');console.log(JSON.stringify(result.runs.map(d=>[d.outside,d.total_branch_checks,d.unique_labelled_examples])));
