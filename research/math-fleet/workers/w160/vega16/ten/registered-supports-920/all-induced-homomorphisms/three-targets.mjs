import fs from 'node:fs';

function exactColor(n,source,targetSize,targetEdges){
 const adj=Array.from({length:n},()=>[]),target=Array.from({length:targetSize},()=>Array(targetSize).fill(0));for(const [i,j]of source){adj[i].push(j);adj[j].push(i)}for(const [i,j]of targetEdges)target[i][j]=target[j][i]=1;
 const phi=Array(n).fill(-1);let nodes=0;function search(){nodes++;let v=-1,possible=null;for(let i=0;i<n;i++)if(phi[i]===-1){let opts=[];for(let c=0;c<targetSize;c++)if(adj[i].every(j=>phi[j]<0||target[c][phi[j]]))opts.push(c);if(!possible||opts.length<possible.length||(opts.length===possible.length&&adj[i].length>adj[v].length)){v=i;possible=opts}}
 if(v===-1)return phi.slice();for(const c of possible){phi[v]=c;const p=search();if(p)return p}phi[v]=-1;return null}
 return {map:search(),nodes};}

function verifyThreeTargets(data, pair, extension, findColor) {
  function assert(ok, message) {
    if (!ok) throw Error(message);
  }
  const containsEdge = (edges, x, y) => edges.some(([a,b]) => (x===a && y===b) || (x===b && y===a));
  const onVertices = (edges, mask) => edges.filter(([i,j]) => (mask>>i&1) && (mask>>j&1));
  function validMap(phi, n, order, source, target) {
    return phi.length === n && phi.every(x => Number.isInteger(x) && 0 <= x && x < order)
      && source.every(([u,v]) => containsEdge(target,phi[u],phi[v]));
  }
  const triangle = [[0,1],[0,2],[1,2]];
  const completeFour = [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
  const [F,G] = pair.patterns.map(p => p.edges);
  const injection = extension.ten_target_into_grotzsch;
  const miss = extension.grotzsch_missing_vertex;
  assert(new Set(injection).size === 10 && !injection.includes(miss) && 5<=miss && miss<10, "omitted shadow");
  assert(validMap(injection,10,11,data.targetEdges,G), "ten-class target inclusion");
  for(let i=0;i<10;i++) for(let j=0;j<10;j++)
    assert(containsEdge(data.targetEdges,i,j) === containsEdge(G,injection[i],injection[j]), "induced target identity");
  assert(validMap(extension.ten_target_into_triangle,10,3,data.targetEdges,triangle), "ten-class three-coloring");
  assert(validMap(extension.full_vega_into_K4,16,4,data.sourceEdges,completeFour), "Vega16 four-coloring");
  const incompatible = findColor(11,F,11,G);
  assert(incompatible.map === null && incompatible.nodes === extension.f_not_into_grotzsch_nodes,"F cannot map to Grötzsch");
  const gColor = findColor(11,G,3,triangle);
  assert(gColor.map === null, "Grötzsch is four-chromatic");
  for(const {mask,map} of extension.g_only_maxima)
    assert(validMap(map,16,11,onVertices(data.sourceEdges,mask),G), "Grötzsch target on maximal additional support");
  for(const {mask,map} of extension.f_only_maxima)
    assert(validMap(map,16,3,onVertices(data.sourceEdges,mask),triangle), "proper three-coloring on additional support");
  const contained = (m,rows) => rows.some(row => (row.mask & m)===m);
  let toTriangle=0, toGrotzsch=0, toTen=0, retracts=0;
  for(let m=0;m<65536;m++) {
    const seeds=pair.minimal_support_embeddings.filter(row=>(m&row.mask)===row.mask);
    const hasF=seeds.some(row=>row.images[0]!==null);
    const hasG=seeds.some(row=>row.images[1]!==null);
    const ten=contained(m,data.positive);
    const triangle=ten || contained(m,extension.f_only_maxima);
    const grotzsch=ten || contained(m,extension.g_only_maxima);
    assert(triangle===!hasG && grotzsch===!hasF && ten===(!hasF&&!hasG),"target characterizations at mask "+m);
    toTriangle+=Number(triangle); toGrotzsch+=Number(grotzsch); toTen+=Number(ten);
    if(hasG&&grotzsch)retracts++;
  }
  const sample=extension.counterexample;
  const expected=[];
  const V=sample.product_vertices;
  for(let j=0;j<V.length;j++) for(let i=0;i<j;i++)
    if(Math.floor(V[i]/11)!==Math.floor(V[j]/11)&&containsEdge(G,V[i]%11,V[j]%11))expected.push([i,j]);
  assert(JSON.stringify(expected)===JSON.stringify(sample.edges),"product-induced counterexample");
  const impossible=findColor(V.length,sample.edges,10,data.targetEdges);
  assert(impossible.map===null&&impossible.nodes===sample.negative_direct_nodes,"counterexample unexpectedly maps to the ten-vertex target");
  return {counterexample_vertices:V.length,counterexample_edges:sample.edges.length,supports:65536,to_triangle:toTriangle,four_chromatic:65536-toTriangle,to_grotzsch:toGrotzsch,to_deleted_shadow:toTen,grotzsch_retracts:retracts,maximal_extra_grotzsch_maps:extension.g_only_maxima.length,maximal_extra_triangle_maps:extension.f_only_maxima.length};
}

const read=name=>JSON.parse(fs.readFileSync(new URL(name,import.meta.url),'utf8'));
console.log(JSON.stringify(verifyThreeTargets(read('certificate.json'),read('two-patterns.json'),read('three-targets.json'),exactColor),null,2));
