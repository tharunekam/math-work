import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
const base=process.argv[2];
if(!base)throw Error('Usage: node generate.mjs HISTORICAL_CHECKOUT');
const pins={"original_owner":"960e5345d8fdb1bd7d7ca50cd8c80d73c1876caa","source_files":{"research/math-fleet/workers/w160/vega16/graph-audit.json":{"git":"ef3f1feb4972d4ad9a0465de1addb720d15e6273","sha":"eb384a1ae87ce4721a600e9816cdd37e12a39421ebe28d33dd0849e94416af10"},"research/math-fleet/workers/w160/vega16/support-homomorphisms.json":{"git":"5108542b1eb799776dfe73c4730f7f21c4db0f4f","sha":"469c7b5c2dc4f31d40fc08a9ef54b4c5adaa19850e9dd226e3337b578be853d6"},"research/math-fleet/workers/w160/vega16/nine/support-extension.json":{"git":"16b94f93f3dd4b9ce7cae4c6e61adde05dd67af3","sha":"f6ed682e62d63fe73135c0189cf5b5e64645e33030a3ac606f47ceb0b613ff02"},"research/math-fleet/workers/w160/vega16/ten/support-extension.json":{"git":"5594dd548a8daa36035bb11e127f0e314f53eea5","sha":"66825d9159e74e33a8abd75d7d153d376da03802a2d48ad268569b2149188de0"}},"inputs":{"W160Mask":"54174baa96d7350e1211bd735a4ec250c4d03a22","SupportLift":"ebd5533934c53532973a9373b319ea2e463e313f","TenMeaning":"17b9a9d9a80601509ec667637102ed06360bc9b9","polytope":"147a8b576d5cbc480925b2a558ae83a712ed0213"},"ten_class_assembly":"3fc00dd6f137b9b321441f6398ab1ba6149a559f","original_theorem":"W160OriginalEvidence.ten_class_sparse_half","exported_theorem":"W160OriginalEvidence.registered_mask_on_table_support","status":"All 59 finite support maps and 920 incremental cases checked by independent integer enumeration. The three accompanying Lean module sources are awaiting an original native compilation together with their prerequisites."};
function get(p){const b=fs.readFileSync(path.join(base,p));const git=createHash('sha1').update('blob '+b.length).update(Uint8Array.of(0)).update(b).digest('hex');const sha=createHash('sha256').update(b).digest('hex');if(git!==pins.source_files[p].git||sha!==pins.source_files[p].sha)throw Error('source mismatch '+p);return JSON.parse(b.toString('utf8'))}
const src='research/math-fleet/workers/w160/vega16/';
const all=['graph-audit.json','support-homomorphisms.json','nine/support-extension.json','ten/support-extension.json'].map(n=>get(src+n));

function auditNegativeHom(graph,wagner,nine,ten){
 const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
 const degree=new Uint8Array(65536);for(let x=1;x<65536;x++)degree[x]=1+degree[x&(x-1)];
 const target=Array(10).fill(0), adj=Array(16).fill(0);for(const [a,b] of graph.edges){adj[a]|=1<<b;adj[b]|=1<<a}for(const [a,b] of ten.targetEdges){target[a]|=1<<b;target[b]|=1<<a}
 const filt=[0x300,0x1800,0x4200,0x9000],known=[...wagner.maximal_homomorphic_masks,...nine.maximalHomomorphisms,...ten.maximalHomomorphisms], out=[];
 for(let mask=0;mask<65536;mask++)if((mask&255)&&filt.every(f=>f&mask)&&!known.some(r=>(r.mask&mask)===mask))out.push(mask);
 if(out.length!==767)throw Error("wrong support list "+out.length);
 const minimal=out.filter(M=>!out.some(m=>m!==M&&(M&m)===m));
 const calls=[];let stackNodes=0;
 function hom(mask){const dom=Array.from({length:16},()=>1023);
  const walk=(M,D)=>{stackNodes++;if(!M)return true;let i=-1,rank=Infinity;for(let S=M;S;S&=S-1){const x=31-Math.clz32(S&-S);const k=16*degree[D[x]]-degree[adj[x]&M];if(k<rank){rank=k;i=x}}
   for(let choices=D[i];choices;choices&=choices-1){const v=31-Math.clz32(choices&-choices),D2=D.slice();let good=true;for(let nb=adj[i]&M;nb;nb&=nb-1){const j=31-Math.clz32(nb&-nb);D2[j]&=target[v];if(!D2[j]){good=false;break}}if(good&&walk(M^(1<<i),D2))return true}
   return false;
  };return walk(mask,dom);
 }
 const yes=new Uint8Array(65536), negatives=[],pos=[],counts={tested:0,known_positive:0,inherited_negative:0,full_positive:0,full_negative:0};
 for(let M=0;M<65536;M++){let neg=false;for(let x=M;x;x&=x-1){if(!yes[M^(x&-x)]){neg=true;break}}
 if(neg){counts.inherited_negative++;continue}
 if(ten.maximalHomomorphisms.some(r=>(r.mask&M)===M)){yes[M]=1;counts.known_positive++;continue}
 counts.tested++;const prev=stackNodes;if(hom(M)){yes[M]=1;counts.full_positive++}else{counts.full_negative++;negatives.push([M,stackNodes-prev])}}
 for(let M=0;M<65536;M++){if(!yes[M])continue;let extend=false;for(let x=65535^M;x;x&=x-1)if(yes[M|(x&-x)]){extend=true;break}if(!extend)pos.push(M)}
 const coveredNeg=out.every(M=>negatives.some(([m])=>(m&M)===m));if(!coveredNeg)throw Error('bad negative coverage');return{counts,search_nodes:stackNodes,full_hom_pairs:yes.reduce((s,x)=>s+x,0),maximal_positive:pos,minimal_negative:negatives,negative_sizes:negatives.reduce((a,[m])=>(a[degree[m]]=(a[degree[m]]||0)+1,a),{}),positive_sizes:pos.reduce((a,m)=>(a[degree[m]]=(a[degree[m]]||0)+1,a),{}),residual_minimal:minimal,out_cover:out.map(M=>[M,negatives.findIndex(([m])=>(m&M)===m)])};}

function exactMaps(sourceEdges,targetEdges,positiveMasks){
 const source=Array.from({length:16},()=>[]),target=Array.from({length:10},()=>Array(10).fill(false));
 for(const [i,j] of sourceEdges){source[i].push(j);source[j].push(i)}for(const [i,j] of targetEdges)target[i][j]=target[j][i]=true;
 return positiveMasks.map(mask=>{const colors=Array(16).fill(-1);
  function assign(left){if(!left)return true;
   let vertex=-1,available=null,degree=-1;
   for(let v=0;v<16;v++)if(((mask>>v)&1)&&colors[v]===-1){const possible=[];for(let c=0;c<10;c++)if(source[v].every(u=>colors[u]===-1||target[c][colors[u]]))possible.push(c);
    const deg=source[v].filter(u=>((mask>>u)&1)&&colors[u]===-1).length;
    if(!available||possible.length<available.length||(possible.length===available.length&&deg>degree)){vertex=v;available=possible;degree=deg}}
   for(const c of available){colors[vertex]=c;if(assign(left-1))return true}colors[vertex]=-1;return false}
  if(!assign(colors.filter((_,i)=>(mask>>i)&1).length))throw Error("positive mask has no map "+mask);return{mask,colors:colors.map(x=>x<0?0:x)};
 });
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

const r=auditNegativeHom(...all),sourceEdges=all[0].edges,targetEdges=all[3].targetEdges;
const negative=r.minimal_negative.map(([mask])=>mask),positive=exactMaps(sourceEdges,targetEdges,r.maximal_positive);
const packet={source_commit:pins.original_owner,source_graph:pins.source_files[src+'graph-audit.json'],target_from:pins.source_files[src+'ten/support-extension.json'],sourceEdges,targetEdges,positive,negative,isomorphism_classes:classifyObstructions(sourceEdges,negative)};
const saved=JSON.parse(fs.readFileSync(new URL('certificate.json',import.meta.url),'utf8'));
if(JSON.stringify(saved)!==JSON.stringify(packet))throw Error('generated certificate mismatch');
console.log(JSON.stringify({search_nodes:r.search_nodes,counts:r.counts,positive:positive.length,negative:negative.length}));
