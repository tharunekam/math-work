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

const read=name=>readFileSync(join(folder,name),'utf8');
const bank=catalogue(read('representatives.tsv')),out=[];
for(let i=0;i<94;i++)out.push(...generatePage(read('../NineQuartetPage'+String(i).padStart(2,'0')+'.lean'),bank));
for(let pg=0;pg<10;pg++){const text=out.slice(47*pg,47*(pg+1)).map(JSON.stringify).join('\n')+'\n';
 const name='maps-'+String(pg).padStart(2,'0')+'.jsonl';
 if(process.argv.includes('--write'))writeFileSync(join(folder,name),text);else if(read(name)!==text)throw Error('different explicit bijections in '+name);
}
console.log(JSON.stringify({status:'PASS',charts:out.length,explicit_permutations:out.reduce((n,c)=>n+c.quartets.length,0)}));
