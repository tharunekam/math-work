import fs from 'node:fs';

function exactColor(n,source,targetSize,targetEdges){
 const adj=Array.from({length:n},()=>[]),target=Array.from({length:targetSize},()=>Array(targetSize).fill(0));for(const [i,j]of source){adj[i].push(j);adj[j].push(i)}for(const [i,j]of targetEdges)target[i][j]=target[j][i]=1;
 const phi=Array(n).fill(-1);let nodes=0;function search(){nodes++;let v=-1,possible=null;for(let i=0;i<n;i++)if(phi[i]===-1){let opts=[];for(let c=0;c<targetSize;c++)if(adj[i].every(j=>phi[j]<0||target[c][phi[j]]))opts.push(c);if(!possible||opts.length<possible.length||(opts.length===possible.length&&adj[i].length>adj[v].length)){v=i;possible=opts}}
 if(v===-1)return phi.slice();for(const c of possible){phi[v]=c;const p=search();if(p)return p}phi[v]=-1;return null}
 return {map:search(),nodes};}

function injectivePattern(src,n,toEdges,vertices){
 const X=Array.from({length:n},()=>Array(n).fill(0)),Y=Array.from({length:16},()=>Array(16).fill(0));
 for(const [a,b] of src)X[a][b]=X[b][a]=1;for(const [a,b] of toEdges)Y[a][b]=Y[b][a]=1;
 const deg=X.map(r=>r.reduce((a,b)=>a+b));const yd=vertices.map(v=>vertices.filter(u=>Y[v][u]).length);const map=Array(n).fill(-1);
 function search(used){let v=-1,possible=null;for(let i=0;i<n;i++)if(map[i]===-1){const opts=vertices.filter((j,k)=>!(used&(1<<j))&&deg[i]<=yd[k]&&map.every((z,l)=>z<0||!X[l][i]||Y[z][j]));if(!possible||opts.length<possible.length||(possible.length===opts.length&&deg[i]>deg[v])){v=i;possible=opts}}
 if(v===-1)return map.slice();for(const j of possible){map[v]=j;const z=search(used|(1<<j));if(z)return z}map[v]=-1;return null}
 return search(0);
}

function replayForbiddenPair(data,pair,findColor,findEmbedding){
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 const adjacent=(E,x,y)=>E.some(([a,b])=>(a===x&&b===y)||(a===y&&b===x));
 const validMap=(map,n,t,E,T)=>Array.isArray(map)&&map.length===n&&map.every(k=>Number.isInteger(k)&&k>=0&&k<t)&&E.every(([a,b])=>adjacent(T,map[a],map[b]));
 const K3=[[0,1],[0,2],[1,2]],names=["sixteen_edges","grotzsch"];
 const canonical=[];for(let i=0;i<5;i++)canonical.push([i,(i+1)%5],[i+5,(i+1)%5],[i+5,(i+4)%5],[i+5,10]);
 assert(JSON.stringify(pair.patterns[1].edges)===JSON.stringify(canonical),"second pattern must be the Mycielskian of the 5-cycle");
 const roots=data.negative.slice();
 assert(pair.minimal_support_embeddings.length===roots.length,"missing negative seeds");
 const checked=pair.patterns.map((pattern,h)=>{
  const E=pattern.edges;
  assert(E.length===[16,20][h]&&E.every(([a,b])=>Number.isInteger(a)&&Number.isInteger(b)&&a>=0&&a<11&&b>=0&&b<11&&a!==b),"pattern dimensions");
  const impossible=findColor(11,E,10,data.targetEdges);
  assert(impossible.map===null&&impossible.nodes===pattern.negative_nodes,"negative direct search");
  assert(pattern.single_edge_deletion_maps.length===E.length,"missing deletion");
  for(let e=0;e<E.length;e++)assert(validMap(pattern.single_edge_deletion_maps[e],11,10,E.filter((_,k)=>k!==e),data.targetEdges),"edge deletion map");
  const tric=findColor(11,E,3,K3);
  assert(JSON.stringify(tric.map)===JSON.stringify(pattern.proper_three_coloring),"coloring");
  return{pattern:names[h],edges:E.length,negative_search_nodes:impossible.nodes,verified_edge_deletions:E.length,three_colorable:!!tric.map};
 });
 const records=pair.minimal_support_embeddings.map((row,i)=>{
  assert(roots[i]===row.mask&&row.images.length===2,"support identity");
  const vertices=Array.from({length:16},(_,i)=>i).filter(i=>(row.mask>>i)&1);
  return row.images.map((saved,h)=>{
   const E=pair.patterns[h].edges;
   const exact=findEmbedding(E,11,data.sourceEdges,vertices);
   assert(JSON.stringify(exact)===JSON.stringify(saved),"subgraph embedding search");
   if(exact)assert(new Set(exact).size===11&&exact.every(v=>vertices.includes(v))&&validMap(exact,11,16,E,data.sourceEdges),"embedding edge");
   return !!exact;
  });
 });
 let edgeImages=0;
 for(const {mask,colors} of data.positive){
  const edges=data.sourceEdges.filter(([i,j])=>(mask>>i&1)&&(mask>>j&1));
  assert(validMap(colors,16,10,edges,data.targetEdges),"maximal positive homomorphism");edgeImages+=edges.length;
 }
 const census={},coarse={};for(let mask=0;mask<65536;mask++){
  const pos=data.positive.some(p=>(mask&p.mask)===mask);
  let F=false,G=false;
  for(let j=0;j<roots.length;j++)if((mask&roots[j])===roots[j]){F||=records[j][0];G||=records[j][1]}
  assert(pos!==Boolean(F||G),"positive vs forbidden partition "+mask);
  const key=F?(G?"both":"sixteen_edges_only"):(G?"grotzsch_only":"neither");
  census[key]=(census[key]||0)+1;if((mask&255)&&[0x300,0x1800,0x4200,0x9000].every(q=>mask&q))coarse[key]=(coarse[key]||0)+1;
 }
 for(const k of Object.keys(census))assert(census[k]===pair.all_support_counts[k],"global counts");
 return {checked,positive_edge_images:edgeImages,classified_vertex_sets:65536,census,coarsely_admissible:coarse};
}

const data=JSON.parse(fs.readFileSync(new URL('certificate.json',import.meta.url),'utf8'));
const pair=JSON.parse(fs.readFileSync(new URL('two-patterns.json',import.meta.url),'utf8'));
console.log(JSON.stringify(replayForbiddenPair(data,pair,exactColor,injectivePattern),null,2));
