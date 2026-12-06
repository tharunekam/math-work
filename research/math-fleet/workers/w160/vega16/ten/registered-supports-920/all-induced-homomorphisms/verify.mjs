import fs from 'node:fs';
const read=name=>JSON.parse(fs.readFileSync(new URL(name,import.meta.url),'utf8'));

function verifyAllSupports(packet){
 function require(ok,why){if(!ok)throw Error(why)}
 const {sourceEdges,targetEdges,positive,negative}=packet;
 const target=Array.from({length:10},()=>Array(10).fill(false));
 for(const [i,j] of targetEdges){require(Number.isInteger(i)&&Number.isInteger(j)&&0<=i&&i<j&&j<10,"invalid target edge");target[i][j]=target[j][i]=true}
 const vertices=m=>Array.from({length:16},(_,i)=>i).filter(i=>(m>>i)&1);
 let verifiedPositiveEdges=0;
 for(const {mask,colors} of positive){require(colors.length===16&&colors.every(i=>Number.isInteger(i)&&i>=0&&i<10),"invalid color");for(const [i,j] of sourceEdges)if((mask>>i&1)&&(mask>>j&1)){require(target[colors[i]][colors[j]],"bad edge image");verifiedPositiveEdges++}}
 let eliminationSteps=0,tableRows=0,maxBoundary=0;
 function possible(mask){
  const isEdge=(i,j)=>sourceEdges.some(([a,b])=>(a===i&&b===j)||(a===j&&b===i));
  let remaining=vertices(mask);
  // Each factor is true exactly on color tuples extendible through its eliminated variables.
  const edgeTable=new Uint8Array(100);
  for(let j=0;j<10;j++)for(let i=0;i<10;i++)edgeTable[i+10*j]=target[i][j]?1:0;
  let factors=[];
  for(const i of remaining)for(const j of remaining)if(i<j&&isEdge(i,j))factors.push({scope:[i,j],values:edgeTable});
  const color=new Uint8Array(16);
  while(remaining.length){
   function boundary(x){const vs=new Set();for(const f of factors)if(f.scope.includes(x))for(const u of f.scope)if(u!==x)vs.add(u);return [...vs].sort((a,b)=>a-b)}
   let variable=remaining[0],neighbors=boundary(variable);
   for(const v of remaining){const n=boundary(v);if(n.length<neighbors.length){variable=v;neighbors=n}}
   const incident=factors.filter(f=>f.scope.includes(variable));factors=factors.filter(f=>!f.scope.includes(variable));remaining=remaining.filter(v=>v!==variable);
   const table=new Uint8Array(10**neighbors.length);tableRows+=table.length;maxBoundary=Math.max(maxBoundary,neighbors.length);eliminationSteps++;
   for(let i=0;i<table.length;i++){let code=i;for(const u of neighbors){color[u]=code%10;code=Math.floor(code/10)}
    for(let c=0;c<10;c++){color[variable]=c;let feasible=true;for(const f of incident){let index=0;for(let k=f.scope.length-1;k>=0;k--)index=10*index+color[f.scope[k]];if(!f.values[index]){feasible=false;break}}if(feasible){table[i]=1;break}}
   }
   if(!table.some(x=>x!==0))return false;
   factors.push({scope:neighbors,values:table});
  }
  return factors.every(f=>f.values[0]===1);
 }
 for(const mask of negative)require(!possible(mask),"forbidden support admits coloring "+mask);
 let yes=0,no=0,coarse=0,coarseYes=0,coarseNo=0;
 for(let m=0;m<65536;m++){const p=positive.some(({mask})=>(mask&m)===m),n=negative.some(mask=>(mask&m)===mask);
  require(p!==n,"antichains do not partition support "+m);if(p)yes++;else no++;
  if((m&255)&&[0x300,0x1800,0x4200,0x9000].every(q=>m&q)){coarse++;if(p)coarseYes++;else coarseNo++}
 }
 for(const {mask} of positive)require(positive.filter(p=>(mask&p.mask)===mask).length===1,"nonmaximal positive mask");
 for(const mask of negative)require(negative.filter(n=>(mask&n)===n).length===1,"nonminimal negative mask");
 return {supports:65536,homomorphic:yes,nonhomomorphic:no,coarse,coarse_homomorphic:coarseYes,coarse_nonhomomorphic:coarseNo,positive_maxima:positive.length,negative_minima:negative.length,verified_positive_edge_images:verifiedPositiveEdges,negative_elimination_steps:eliminationSteps,negative_elimination_table_rows:tableRows,maximum_boundary_variables:maxBoundary};
}

function classifyObstructions(sourceEdges,negative){
 const adj=Array.from({length:16},()=>Array(16).fill(0));for(const [a,b] of sourceEdges)adj[a][b]=adj[b][a]=1;
 const vertices=m=>Array.from({length:16},(_,x)=>x).filter(i=>(m>>i)&1);
 function signature(v,V){const deg=i=>V.filter(j=>adj[i][j]).length;return deg(v)+"/"+V.filter(j=>adj[v][j]).map(deg).sort((a,b)=>a-b).join(",")}
 function isom(A,B){const sa=A.map(v=>signature(v,A)),sb=B.map(v=>signature(v,B));const assigned=Array(A.length).fill(-1);
 function walk(used){let best=-1,domain=null;for(let a=0;a<A.length;a++)if(assigned[a]===-1){const allowed=[];for(let b=0;b<B.length;b++)if(!(used&(1<<b))&&sa[a]===sb[b]&&assigned.every((v,i)=>v===-1||adj[B[v]][B[b]]===adj[A[i]][A[a]]))allowed.push(b);if(!domain||allowed.length<domain.length){best=a;domain=allowed}}
 if(best<0)return assigned.map(i=>B[i]);for(const b of domain){assigned[best]=b;const got=walk(used|(1<<b));if(got)return got}assigned[best]=-1;return null
 }return walk(0)}
 const classes=[];
 for(const m of negative){const V=vertices(m);let found=false;
 for(const entry of classes){const map=isom(vertices(entry.representative),V);if(map){entry.members.push({mask:m,images:map});found=true;break}}
 if(!found)classes.push({representative:m,members:[{mask:m,images:V}]});
 }
 for(const entry of classes)for(const {mask,images} of entry.members){const A=vertices(entry.representative),B=vertices(mask);
 if(images.length!==A.length||new Set(images).size!==B.length||!images.every(v=>B.includes(v))||!A.every((a,i)=>A.every((b,j)=>adj[a][b]===adj[images[i]][images[j]])))throw Error("isomorphism failure")}
 return classes;
}

function inducedSymmetry(sourceEdges,negative,positive){
 const adj=Array.from({length:16},()=>Array(16).fill(0));for(const [a,b] of sourceEdges)adj[a][b]=adj[b][a]=1;
 const degree=adj.map(r=>r.reduce((a,b)=>a+b,0));
 const types=adj.map((row,i)=>degree[i]+"/"+row.flatMap((e,j)=>e?[degree[j]]:[]).sort((a,b)=>a-b).join(","));
 const maps=[];function assign(phi,used){let v=-1,poss=null;
 for(let i=0;i<16;i++)if(phi[i]===-1){const available=Array.from({length:16},(_,i)=>i).filter(j=>!(used&(1<<j))&&types[i]===types[j]&&phi.every((x,k)=>x===-1||adj[k][i]===adj[x][j]));if(!poss||available.length<poss.length){poss=available;v=i}}
 if(v===-1){maps.push(phi.slice());return}for(const j of poss){phi[v]=j;assign(phi,used|(1<<j));phi[v]=-1}
 }assign(Array(16).fill(-1),0);
 const image=(mask,phi)=>phi.reduce((s,y,x)=>s+(((mask>>x)&1)<<y),0);
 function orbits(rows){const finite=new Set(rows),rem=new Set(rows),out=[];for(const m of rows){if(!rem.has(m))continue;const orb=Array.from(new Set(maps.map(g=>image(m,g)))).sort((a,b)=>a-b);for(const v of orb){if(!finite.has(v))throw Error("symmetry outside incidence antichain");rem.delete(v)}out.push(orb)}return out}
 return {automorphisms:maps,negative_orbits:orbits(negative),positive_orbits:orbits(positive)};
}

const data=read('certificate.json'),expected=read('receipt.json');
const verified=verifyAllSupports(data);
for(const [key,val] of Object.entries(verified))if(expected[key]!==val)throw Error('receipt mismatch: '+key);
const iso=classifyObstructions(data.sourceEdges,data.negative);
if(JSON.stringify(iso)!==JSON.stringify(data.isomorphism_classes))throw Error('forbidden graph isomorphism mismatch');
const sym=inducedSymmetry(data.sourceEdges,data.negative,data.positive.map(g=>g.mask));
if(sym.automorphisms.length!==expected.source_automorphism_group_order||sym.negative_orbits.length!==expected.source_automorphism_orbits_of_negative_minima||sym.positive_orbits.length!==expected.source_automorphism_orbits_of_positive_maxima)throw Error('ambient group mismatch');
console.log(JSON.stringify({...verified,unlabelled_forbidden_graphs:iso.length},null,2));
