#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path");
const source=JSON.parse(fs.readFileSync(path.join(__dirname,"../perfect/model-root-counts.json"),"utf8"));
const receipt=JSON.parse(fs.readFileSync(path.join(__dirname,"lift-census.json"),"utf8"));
if(source.source.git_blob!==receipt.canonical_source_blob)throw Error("source mismatch");
const R=Array.from({length:35},(_,i)=>i);
const matrix=f=>R.map(i=>R.map(j=>f(i,j)));
const gram=A=>matrix((i,j)=>R.reduce((s,k)=>s+A[i][k]*A[j][k],0)-3*Number(i===j));
const distant=A=>matrix((i,j)=>1+5*Number(i===j)-R.reduce((s,k)=>s+A[i][k]*A[k][j],0));
const models=source.models.map(m=>{
 const B=matrix((i,j)=>Number(i===j)+Number(m.b[i]===j)+Number(m.c[i]===j));
 const C=gram(B),D=distant(C),Dprime=distant(gram(matrix((i,j)=>B[j][i])));
 return {model:m.model,B,C,D,Dprime};
});
function enumerateLift() {
 const pairs=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)pairs.push((1<<i)|(1<<j));
 const edges=[],tree=[],free=[],component=Array.from({length:10},(_,i)=>i);
 for(let a=0;a<10;a++)for(let b=a+1;b<10;b++)if(!(pairs[a]&pairs[b])){
  const color=Math.log2(31^(pairs[a]|pairs[b])),id=edges.length;
  edges.push([a,b,color]);
  if(component[a]!==component[b]){
   const old=component[b],nw=component[a];for(let i=0;i<10;i++)if(component[i]===old)component[i]=nw;
   tree.push(id);
  }else free.push(id);
 }
 const pairings=xs=>{if(!xs.length)return [[]];const [a,...tail]=xs;return tail.flatMap((b,i)=>pairings(tail.filter((_,j)=>i!==j)).map(p=>[[a,b],...p]));};
 const match=pairings([0,1,2,3,4,5]);
 const stats=[],sol=[];
 for(let mask=0;mask<64;mask++){
  const columns=Array.from({length:20},()=>[]),groups=Array.from({length:5},()=>[]);
  for(let e=0;e<15;e++){
   const [a,b,i]=edges[e],fi=free.indexOf(e),voltage=fi>=0?((mask>>fi)&1):0;
   for(let t=0;t<2;t++){const u=5+2*e+t;columns[2*a+t].push(u);columns[2*b+(t^voltage)].push(u);groups[i].push(u);}
  }
  const mk=()=>Array.from({length:35},()=>0n),C=mk(),bit=i=>1n<<BigInt(i);
  const add=(a,b)=>{C[a]|=bit(b);C[b]|=bit(a);};
  for(const col of columns){
   if(col.length!==3)throw Error("incorrect line");
   for(let j=0;j<3;j++)for(let k=j+1;k<3;k++)add(col[j],col[k]);
  }
  for(let i=0;i<5;i++)for(const u of groups[i])add(i,u);
  const good=()=>{for(let a=0;a<35;a++)for(let b=a+1;b<35;b++){const z=C[a]&C[b];if(z&&(z&(z-1n)))return false;}return true;};
  const toggle=(i,m)=>{
   for(const [r,s] of match[m]){const a=groups[i][r],b=groups[i][s];C[a]^=bit(b);C[b]^=bit(a);}
  };
  const domains=groups.map((_,i)=>match.map((_,j)=>j).filter(m=>{toggle(i,m);const yes=good();toggle(i,m);return yes;}));
  let nodes=0,count=0,goodPairs=0;
  const compat=Array.from({length:5},()=>Array.from({length:5},()=>Array.from({length:15},()=>Array(15).fill(false))));
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(const a of domains[i])for(const b of domains[j]){
   toggle(i,a);toggle(j,b);const g=good();toggle(i,a);toggle(j,b);
   compat[i][j][a][b]=g;compat[j][i][b][a]=g;
   if(g)goodPairs++;
  }
  const go=acc=>{
   nodes++;const i=acc.length;
   if(i===5){
    if(!good())throw Error("compat failure");
    const B=Array.from({length:35},()=>Array(35).fill(0));
    columns.forEach((col,j)=>col.forEach(p=>B[p][j]=1));
    for(let h=0;h<5;h++)match[acc[h]].forEach(([r,s],k)=>{const l=20+3*h+k;B[h][l]=1;B[groups[h][r]][l]=1;B[groups[h][s]][l]=1;});
    count++;sol.push({mask,matches:acc,B});return;
   }
   for(const m of domains[i])if(acc.every((x,j)=>compat[i][j][m][x])){
    toggle(i,m);go([...acc,m]);toggle(i,m);
   }
  };go([]);
  stats.push({mask,domains:domains.map(d=>d.length),nodes,count,goodPairs});
 }
 return{pairs,edges,tree,free,match,stats,sol};
}
function attachCanonical(lifts,models){
 const {pairs,edges,match,sol}=lifts;
 const components=M=>{const seen=new Set(),out=[];for(let i=0;i<M.length;i++)if(!seen.has(i)){const a=[i];seen.add(i);for(let j=0;j<a.length;j++)for(let y=0;y<M.length;y++)if(M[a[j]][y]&&!seen.has(y)){seen.add(y);a.push(y);}out.push(a);}return out;};
 const permutations=xs=>xs.length?xs.flatMap((a,k)=>permutations(xs.filter((_,j)=>j!==k)).map(p=>[a,...p])):[[]];
 const R=Array.from({length:35},(_,i)=>i),Z=new Set(R);
 const witnesses=[],stats=[];
 for(const model of models){
  const {B,C,D,Dprime}=model;
  const P=components(D),L=components(Dprime),S=P.find(p=>p.length===5);
  if(!S)throw Error("no distinguished clique");
  if(S.some(a=>S.some(b=>a!==b&&!D[a][b])))throw Error("not K5");
  const transversal=R.filter(j=>S.every(i=>!B[i][j]));
  if(transversal.length!==20)throw Error("wrong number of external lines");
  const H=components(transversal.map(a=>transversal.map(b=>Number(a!==b&&R.some(x=>B[x][a]&&B[x][b]))))).map(c=>c.map(u=>transversal[u]));
  if(H.length!==2||H.some(z=>z.length!==10))throw Error("lift is not split");
  const found=new Set();
  for(const anchors of permutations(S))for(let flip=0;flip<2;flip++){
   const group=R.map(x=>anchors.findIndex(y=>C[x][y]));
   const lines=[];
   for(let a=0;a<10;a++)for(let t=0;t<2;t++){
    const expected=31^pairs[a];
    const cols=H[t^flip].filter(j=>R.reduce((s,x)=>B[x][j]?s|(1<<group[x]):s,0)===expected);
    if(cols.length!==1)throw Error("wrong sheet coordinate");
    lines[2*a+t]=cols[0];
   }
   const points=[...anchors],groups=Array.from({length:5},()=>[]);
   for(let e=0;e<15;e++)for(let t=0;t<2;t++){
    const [a,b,i]=edges[e];
    const us=R.filter(x=>B[x][lines[2*a+t]]&&B[x][lines[2*b+t]]);
    if(us.length!==1||group[us[0]]!==i)throw Error("bad lift edge");
    points[5+2*e+t]=us[0];
    groups[i].push(us[0]);
   }
   const matches=groups.map((xs,i)=>match.findIndex(m=>m.every(([j,k])=>C[xs[j]][xs[k]])));
   const soln=sol.findIndex(s=>s.mask===0&&s.matches.every((m,i)=>m===matches[i]));
   if(soln<0)throw Error("canonical reconstruction not in census");
   for(let i=0;i<5;i++)match[matches[i]].forEach(([j,k],h)=>{
    const js=R.filter(l=>B[anchors[i]][l]&&B[groups[i][j]][l]&&B[groups[i][k]][l]);
    if(js.length!==1)throw Error("bad star line");
    lines[20+3*i+h]=js[0];
   });
   if(new Set(points).size!==35||new Set(lines).size!==35)throw Error("non-bijective witness");
   for(const p of R)for(const l of R)if(sol[soln].B[p][l]!==B[points[p]][lines[l]])throw Error("bad incidence");
   if(!found.has(soln)){
    if(witnesses[soln])throw Error("same normalized lift seen in distinct models");
    witnesses[soln]={lift_solution:soln,model:model.model,mask:0,matching_indices:matches,point_image:points,line_image:lines};
    found.add(soln);
   }
  }
  stats.push({model:model.model,point_components:P.map(p=>p.length),line_components:L.map(l=>l.length),distinguished:S,transversal_components:H.map(c=>c.length),normalized_solution_count:found.size,indices:[...found].sort((a,b)=>a-b)});
 }
 if(sol.length!==witnesses.length||witnesses.some(w=>!w))throw Error("uncovered lift solutions");
 return{stats,witnesses};
}
const census=enumerateLift(),out=attachCanonical(census,models);
const exact=(a,b,label)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error("mismatch: "+label);};
for(const [k,field] of Object.entries({pairs:"base_vertex_two_subsets_as_bitsets",edges:"base_edges_vertex_vertex_color",tree:"spanning_tree_edge_indices",free:"free_edge_indices",match:"perfect_matchings_of_six",stats:"lift_statistics"}))exact(census[k],receipt[field],field);
exact(out.stats,receipt.canonical_model_statistics,"model statistics");
exact(out.witnesses,receipt.witnesses,"isomorphisms");
if(census.sol.length!==out.witnesses.length)throw Error("incomplete witness coverage");
for(let i=0;i<census.sol.length;i++){
 const s=census.sol[i],w=out.witnesses[i],B=models[w.model].B;
 if(!w||w.lift_solution!==i||new Set(w.point_image).size!==35||new Set(w.line_image).size!==35)throw Error("nonbijection");
 for(const p of R)for(const l of R)if(s.B[p][l]!==B[w.point_image[p]][w.line_image[l]])throw Error("incidence mismatch");
}
console.log(JSON.stringify({scope:receipt.scope,signatures:census.stats.length,search_nodes:census.stats.reduce((s,v)=>s+v.nodes,0),solutions:census.sol.length,canonical_counts:out.stats.map(s=>s.normalized_solution_count),verified_incidence_equalities:census.sol.length*35*35}));
