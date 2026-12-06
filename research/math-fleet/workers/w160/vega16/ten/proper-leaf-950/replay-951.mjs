import {readFileSync} from 'node:fs';
import {dirname,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';

function checkLeaf(points,policies,edges){
 const D=15360, bound=D*D/25;
 const M=Array.from({length:10},()=>Array(10).fill(0n));let total=0n;
 if(!Array.isArray(policies)||policies.length===0)throw Error("empty policies");
 for(let [w,codes]of policies){const z=BigInt(w);if(z<=0n||codes.length!==10)throw Error("policy");total+=z;
 const H=points.map((p,i)=>{let s=codes[i];if(!Number.isSafeInteger(s)||s<0||s>=10240)throw Error("code");
 const m=s%1024,pivot=Math.floor(s/1024);if((m>>pivot)&1)throw Error("pivot saturated");
 const h=p.map((x,i)=>((m>>i)&1)?x:0);h[pivot]=D/2-h.reduce((x,y)=>x+y,0);
 if(h.some((x,j)=>!Number.isSafeInteger(x)||x<0||x>p[j])||h.reduce((x,y)=>x+y,0)!==D/2)throw Error("infeasible half");return h;});
 const N=H.map(h=>{const v=Array(10).fill(0);for(const [u,w] of edges){v[u]+=h[w];v[w]+=h[u];}return v;});
 for(let i=0;i<10;i++)for(let j=0;j<=i;j++)M[i][j]+=z*BigInt(N[i].reduce((s,v,k)=>s+v*H[j][k],0));
 }
 for(let i=0;i<10;i++)for(let j=0;j<=i;j++)if(M[i][j]>total*BigInt(bound))throw Error("weighted cross cost");
 return 55;
}

function replayOne(c, poly, tri, symmetry, trees, nativeIDs, checkLeaf) {
 const ok=(b,s)=>{if(!b)throw Error(s);};const I=x=>typeof x==="number"&&Number.isSafeInteger(x),weights=r=>tri.simplices[r].map(v=>poly.vertices[v].map(x=>256*x));
 ok(poly.scale===60 && tri.simplices[c.source].length===10, "weight units");
 for(const v of poly.vertices) ok(v.length===10 && v.every(k=>I(k)&&k>=0) && v.reduce((x,y)=>x+y,0)===60,"scaled simplex weights");
 const perm=symmetry.automorphisms[c.action], edges=poly.graphs.find(g=>g.key===poly.target).edges;
 const key=(u,v)=>u<v?u+","+v:v+","+u,edgeSet=new Set(edges.map(([u,v])=>key(u,v)));ok(perm.length===10&&new Set(perm).size===10&&perm.every((x,i)=>perm[x]===i)&&edges.every(([u,v])=>edgeSet.has(key(perm[u],perm[v]))),"graph action");
 let originalLeaves=0,sourceHoles=[],sourcePts,proper=new Set(),donors=new Set(),matrices={},coord=0,sum=0,duals=0,cols=0,leaves=0,policyTests=0;const used=new Set();
 function split(p,e){ok(e.length===2&&e.every(x=>I(x)&&x>=0&&x<10)&&e[0]!==e[1],"cut edge");let [a,b]=e,m=p[a].map((x,k)=>(x+p[b][k])/2);ok(m.every(I),"dyadic scale");let left=p.slice(),right=p.slice();left[b]=m;right[a]=m;return [left,right];}
 function original(node,p,path){if(path===c.hole){function prior(x,k){if(x?.policies)throw Error("designated missing subtree contains a previously positive leaf");if(x?.children){ok(x.children.length===2,"both historical unresolved branches");prior(x.children[0],k+"0");prior(x.children[1],k+"1");return;}sourceHoles.push(k);}prior(node,path);sourcePts=p;return;}if(node?.policies){policyTests+=checkLeaf(p,node.policies,edges);originalLeaves++;return;}if(node?.children){ok(node.children.length===2,"both halves");const pp=split(p,node.edge);original(node.children[0],pp[0],path+"0");original(node.children[1],pp[1],path+"1");return;}sourceHoles.push(path);if(path===c.hole)sourcePts=p;}
 ok(trees[c.source],"original");original(trees[c.source],weights(c.source),"");ok(sourcePts&&sourceHoles.length>0&&sourceHoles.every(x=>x.startsWith(c.hole)),"all missing source leaves covered");
 for(const [id,m] of Object.entries(c.matrices)){ok(I(m.donor)&&tri.simplices[m.donor]&&m.action===c.action&&I(m.D)&&m.D>0,"chart");let pts=weights(m.donor);
 if(m.path===null){ok(nativeIDs.has(m.donor),"already checked whole donor "+m.donor);donors.add(m.donor);}else{ok(typeof m.path==="string"&&/^[01]*$/.test(m.path),"donor path");let tr=trees[m.donor];for(const b of m.path){const j=Number(b);ok(tr?.children?.length===2,"old branch");pts=split(pts,tr.edge)[j];tr=tr.children[j];}ok(tr?.policies,"previous leaf");const name=m.donor+"/"+m.path;if(!proper.has(name)){proper.add(name);policyTests+=checkLeaf(pts,tr.policies,edges);}}
 ok(m.m.length===10&&m.m.every(r=>r.length===10&&r.every(I)),"matrix dimensions");const M=m.m.map(r=>r.map(BigInt)),D=BigInt(m.D);for(let i=0;i<10;i++){ok(M[i].reduce((a,b)=>a+b,0n)===D,"affine row sum");sum++;for(let j=0;j<10;j++){ok(M[i].reduce((s,x,k)=>s+x*BigInt(pts[k][j]),0n)===D*BigInt(sourcePts[i][perm[j]]),"mapped vertex");coord++;}}
 matrices[id]=M;}
 function go(n,path){if("c" in n){ok(Object.keys(n).length===3&&n.c.length===10&&n.c.every(I)&&n.c.some(x=>x!==0),"two-sided split");let a=n.c.map(BigInt);go(n.yes,path.concat([a]));go(n.no,path.concat([a.map(k=>-k)]));return;}let M=matrices[n.index];ok(M,"leaf chart");used.add(String(n.index));leaves++;for(let j=0;j<10;j++){cols++;let f=n.duals[j];if(f===undefined){ok(M.every(r=>r[j]>=0n),"axis positivity");continue;}duals++;let D=BigInt(f.d);ok(D>0n&&Array.isArray(f.path),"dual denominator");let sum=Array(10).fill(0n);for(const [ix,z] of f.path){const t=BigInt(z);ok(t>0n&&I(ix)&&ix>=0&&ix<path.length,"dual coefficient");for(let k=0;k<10;k++)sum[k]+=t*path[ix][k];}for(let k=0;k<10;k++)ok(sum[k]<=D*M[k][j],"dual coordinate");}ok(Object.keys(n.duals).every(k=>/^([0-9])$/.test(k)),"unexpected column");}
 go(c.tree,[]);ok(used.size===Object.keys(c.matrices).length,"unused chart");return {root:c.source,old_positive_source_leaves:originalLeaves,old_remaining_source_leaf:c.hole,previous_missing_leaf_paths:sourceHoles,distinct_whole_native_donors:[...donors].sort((a,b)=>a-b),checked_prior_proper_leaf_ids:[...proper].sort(),weighted_cross_inequalities:policyTests,charts:used.size,affine_row_sums:sum,reconstructed_coordinates:coord,exhaustive_partition_leaves:leaves,nonnegativity_columns:cols,nontrivial_dual_inequalities:duals};}

const dir=dirname(fileURLToPath(import.meta.url));
const data=resolve(dir,"..");
const pins=JSON.parse(readFileSync(resolve(dir,"bindings-951.json")));
function loadBound(root,name,binding,packet=false){
  const raw=readFileSync(resolve(root,name)), sha=createHash("sha256").update(raw).digest("hex");
  const blob=createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex");
  if(raw.length!==binding.bytes||sha!==binding.sha256||blob!==binding.git_blob)throw Error("source mismatch: "+name);
  let text=raw.toString("utf8");
  if(packet)text=text.replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g,'$1"$2"$3');
  return JSON.parse(text);
}
const geo=loadBound(data,"polytope.json",pins.prior["polytope.json"]);
const tri=loadBound(data,"triangulation.json",pins.prior["triangulation.json"]);
const sym=loadBound(data,"symmetry-cover.json",pins.prior["symmetry-cover.json"]);
const trees={};
for(const [name,pin] of Object.entries(pins.prior))if(name.startsWith("hosted-regions/"))Object.assign(trees,loadBound(data,name,pin,true));
const completed=new Set(loadBound(dir,"native-933.json",pins.native).completed_ids);
if(completed.size!==933)throw Error("known native donors");
const report={};for(const root of [136,159,529,662]){
  const cert=loadBound(dir,"root-"+root+".json",pins.certificates[root]);
  if(cert.source!==root||completed.has(root))throw Error("root identity");
  report[root]=replayOne(cert,geo,tri,sym,trees,completed,checkLeaf);
}
const expected=JSON.parse(readFileSync(resolve(dir,"checked-951.json")));
if(JSON.stringify(report)!==JSON.stringify(expected))throw Error("verified report differs");
console.log(JSON.stringify(report,null,2));
