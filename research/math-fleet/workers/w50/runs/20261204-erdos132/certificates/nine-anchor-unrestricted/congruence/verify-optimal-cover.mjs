import {readFileSync,writeFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
const folder=dirname(fileURLToPath(import.meta.url));
function refinement(G) {
 const n=G.length,k=1+Math.max(...G.flat()),edges=Array.from({length:k},()=>[]);
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)edges[G[i][j]].push([i,j]);
 function classes(values) {const keys=[...new Set(values)].sort(),lookup=new Map(keys.map((key,i)=>[key,i]));return [values.map(key=>lookup.get(key)),keys];}
 function histogram(values){const m={};for(const v of values)m[v]=(m[v]||0)+1;return Object.entries(m).sort().map(a=>a.join(':')).join(',');}
 let V=Array(n).fill(0),C=classes(edges.map(es=>String(es.length)))[0],last,key;
 for(let step=0;step<24;step++){
  const vr=G.map((row,i)=>V[i]+'|'+histogram(row.flatMap((c,j)=>i===j?[]:[C[c]+'_'+V[j]])));
  const cr=edges.map((es,c)=>C[c]+'|'+histogram(es.map(([a,b])=>[V[a],V[b]].sort((a,b)=>a-b).join('_'))));
  const [vn,kv]=classes(vr),[cn,kc]=classes(cr);
  key=JSON.stringify([kv,kc,histogram(vn),histogram(cn)]);V=vn;C=cn;
  if(last===kv.length+kc.length)break;last=kv.length+kc.length;
 }
 return {V,C,key};
}
function isomorphism(A,wa,B,wb) {
 const n=A.length,k=wa.C.length;if(k!==wb.C.length)return null;
 const v=Array(n).fill(-1),used=Array(n).fill(false),c=Array(k).fill(-1),back=Array(k).fill(-1);
 const order=Array.from({length:n},(_,i)=>i).sort((a,b)=>wa.V.filter(t=>t===wa.V[a]).length-wa.V.filter(t=>t===wa.V[b]).length);
 function go(t){if(t===n)return true;const i=order[t];
  for(let h=0;h<n;h++){if(used[h]||wa.V[i]!==wb.V[h])continue;let binds=[],ok=true;
   for(let q=0;q<t;q++){const j=order[q],u=A[i][j],w=B[h][v[j]];if(wa.C[u]!==wb.C[w]||(c[u]>=0&&c[u]!==w)||(back[w]>=0&&back[w]!==u)){ok=false;break}if(c[u]<0){c[u]=w;back[w]=u;binds.push([u,w]);}}
   if(ok){v[i]=h;used[h]=true;if(go(t+1))return true;used[h]=false;v[i]=-1;}
   for(const [u,w] of binds){c[u]=-1;back[w]=-1;}}
  return false;}
 if(!go(0))return null;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(c[A[i][j]]!==B[v[i]][v[j]])throw Error('isomorphism witness failed');
 return v;
}
function catalogue(archive) {
 const bank=archive.trim().split(/\r?\n/).slice(1).map(line=>{
  const [id,index,count,rare,word]=line.split('\t');let packed=BigInt(word);
  const G=Array.from({length:13},()=>Array(13).fill(-1));
  for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){G[i][j]=G[j][i]=Number(packed&7n);packed>>=3n;}
  if(packed)throw Error('long catalogue word');return {id:+id,rare:+rare,G,w:refinement(G)};
 });if(bank.length!==325)throw Error('incomplete 325 catalogue');return bank;
}
const dodecagon=Array.from({length:13},(_,i)=>Array.from({length:13},(_,j)=>i===j?-1:i===12||j===12?1:Math.min(Math.abs(i-j),12-Math.abs(i-j))-1));
function generatePage(source,bank) {
 const root=refinement(dodecagon),lookup=new Map();for(let x of bank){if(lookup.has(x.w.key))throw Error('catalogue invariant collision');lookup.set(x.w.key,x)}
 const results=[];
 for(const row of source.matchAll(/def row(\d+) : Table :=\s*⟨(\d+),(\d+),(\[[^\]]*\])/g)){
  const id=+row[1],n=+row[3],mat=row[4].slice(1,-1).split(',').map(BigInt).map(t=>Array.from({length:n+9},(_,j)=>Number((t>>BigInt(4*j))&15n))),quartets=[];
  let pos=0;for(let l=0;l<n;l++)for(let k=0;k<l;k++)for(let j=0;j<k;j++)for(let i=0;i<j;i++,pos++){
   const s=[0,1,2,3,4,5,6,7,8,9+i,9+j,9+k,9+l],names=new Map(),G=s.map(a=>s.map(b=>{if(a===b)return -1;const x=mat[a][b];if(!names.has(x))names.set(x,names.size);return names.get(x)}));
   if(names.size>7)continue;const w=refinement(G),ref=lookup.get(w.key);if(!ref)throw Error('not in original catalogue');
   const candidate=isomorphism(G,w,ref.id===151?dodecagon:ref.G,ref.id===151?root:ref.w);if(!candidate)throw Error('no exact isomorphism '+id+' '+pos);
   const bits=candidate.reduce((s,k,j)=>s+(BigInt(k)<<BigInt(4*j)),0n).toString(16);quartets.push([pos,ref.id,bits]);
  }results.push({id,quartets});
 }if(results.length!==5)throw Error('page inventory');return results;
}
function ninePatterns(pages) {const cases=[];
 for(const src of pages)for(const r of src.matchAll(/def row(\d+) : Table :=\s*⟨(\d+),(\d+),(\[[^\]]*\])/g)){
 const n=9,m=r[4].slice(1,-1).split(',').map(BigInt),G=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?-1:Number((m[i]>>BigInt(4*j))&15n)));
 cases.push({id:+r[1],G,w:refinement(G)});}
 return cases;
}
function quick(G,k) {const out=[];for(let c=0;c<k;c++)out.push(G.map(row=>{let n=0;for(let x of row)if(x===c)n++;return n}).sort().join(''));return out.sort().join('/');}
function prepare(cases){const bank=new Map();for(let x of cases){const k=x.w.C.length,key=quick(x.G,k);
 if(!bank.has(key))bank.set(key,[]);bank.get(key).push(x);}return bank;}
function inspectOrbit(target,bank){let total=0,six=0,eligible=0,inc=new Map();const n=13;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
 const S=[];for(let j=0;j<n;j++)if(j!==a&&j!==b&&j!==c&&j!==d)S.push(j);const palette=new Map();const G=S.map((u,i)=>S.map((v,j)=>{if(i===j)return -1;let t=target.G[u][v];if(!palette.has(t))palette.set(t,palette.size);return palette.get(t)}));
 total++;if(palette.size>6)continue;six++;const candidates=bank.get(quick(G,palette.size));if(!candidates)continue;
 const w=refinement(G);let match=[];for(let x of candidates)if(x.w.key===w.key&&isomorphism(G,w,x.G,x.w))match.push(x.id);
 if(match.length>1)throw Error('primary list not pairwise distinct');if(match.length){eligible++;const id=match[0];inc.set(id,1+(inc.get(id)||0));}
 }
 return {orbit:target.id,nine_subsets:total,using_at_most_six_labels:six,eligible_occurrences:eligible,by_core:Object.fromEntries([...inc].sort((a,b)=>a[0]-b[0]))};
}
const read=name=>readFileSync(join(folder,name),'utf8');
const models=catalogue(read('representatives.tsv'));
const pages=Array.from({length:94},(_,j)=>read('../NineQuartetPage'+String(j).padStart(2,'0')+'.lean'));
const bank=prepare(ninePatterns(pages));
const forward=read('optimal-case-incidences.jsonl').trim().split('\n').map(JSON.parse);
const witness=JSON.parse(read('optimal-core-cover.json'));
const A={models:0,nine_subsets:0,with_at_most_six_lengths:0,matching_occurrences:0,matching_classes:0};
const actual=new Map();
for(const model of models){const row=inspectOrbit(model,bank);A.models++;A.nine_subsets+=row.nine_subsets;A.with_at_most_six_lengths+=row.using_at_most_six_labels;A.matching_occurrences+=row.eligible_occurrences;
 if(Object.keys(row.by_core).length)A.matching_classes++;
 for(const id of Object.keys(row.by_core).map(Number)){if(!actual.has(id))actual.set(id,new Set());actual.get(id).add(model.id);}}
const positive=new Map(witness.positive_orbit_weights),total=[...positive.values()].reduce((a,b)=>a+b,0),reached=new Set();let cap=0;
for(const row of forward){const orbits=[...(actual.get(row.case)||[])].sort((a,b)=>a-b);
 if(orbits.join(',')!==row.coverage.join(','))throw Error('forward and reverse differ for '+row.case);
 const load=orbits.reduce((s,v)=>s+(positive.get(v)||0),0);if(load!==row.dual_load)throw Error('wrong integer dual load');cap=Math.max(cap,load);
 if(orbits.includes(151)&&orbits.length!==1)throw Error('dodecagon chart also covers triangular geometry');
 if(witness.selected.includes(row.case))for(let v of orbits)reached.add(v);}
if(A.models!==325||A.nine_subsets!==232375||A.with_at_most_six_lengths!==49467||A.matching_occurrences!==43557||A.matching_classes!==323||total!==9070174||cap!==999999||total<=9*cap||reached.size!==323||witness.selected.length!==11)throw Error('final check');
console.log(JSON.stringify({status:'PASS',...A,dual_weight:total,single_row_capacity:cap,minimum_core_count:11}));
