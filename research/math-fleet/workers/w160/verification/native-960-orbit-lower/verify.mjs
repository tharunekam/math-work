import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';

function facets(root,poly,tri){
 function det(input){const a=input.map(r=>r.map(BigInt));let prev=1n,sign=1n;for(let i=0;i<a.length-1;i++){let k=i;while(k<a.length&&!a[k][i])k++;if(k===a.length)return 0n;if(k!==i){[a[k],a[i]]=[a[i],a[k]];sign=-sign}const pivot=a[i][i];for(let y=i+1;y<a.length;y++)for(let x=i+1;x<a.length;x++)a[y][x]=(a[y][x]*pivot-a[y][i]*a[i][x])/prev;prev=pivot}return sign*a.at(-1).at(-1)}
 const verts=tri.simplices[root].map(x=>poly.vertices[x]),D=det(verts);if(!D)throw Error("zero");
 const gcd=(x,y)=>y?gcd(y,x%y):x;let forms=[];
 for(let i=0;i<10;i++){let row=[];for(let k=0;k<10;k++){let m=verts.filter((_,j)=>j!==i).map(r=>r.filter((_,j)=>j!==k));row.push(det(m)*(D>0n?1n:-1n)*((i+k)%2?-1n:1n));}let div=row.reduce((s,x)=>gcd(s,x<0n?-x:x),0n);forms.push(row.map(x=>Number(x/div)))}
 for(let a=0;a<10;a++)for(let j=0;j<10;j++){let v=forms[a].reduce((s,x,k)=>s+x*verts[j][k],0);if(j===a?v<=0:v!==0)throw Error("basis")}return forms;
}

function verify(doc,P,T,ledger,facets){
 const fail=m=>{throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),dot=(a,b)=>a.reduce((s,x,j)=>s+x*b[j],0n),ids=Array.from({length:1006},(_,i)=>i),un=ids.filter(x=>!new Set(ledger.completed_ids).has(x));
 if(ledger.native_unique_complete!==960||ledger.completed_ids.length!==960||!eq(un,doc.unverified_whole_simplices))fail("original native population");
 if(P.scale!==60||T.simplices.length!==1006||P.target!==doc.graph)fail("mesh geometry");
 const E=Array.from({length:10},()=>Array(10).fill(0));for(const [i,j] of P.graphs.find(g=>g.key===P.target).edges)E[i][j]=E[j][i]=1;
 const group=[];function permutations(a){if(a.length===10){group.push(a);return}for(let k=0;k<10;k++){if(a.includes(k)||a.some((b,j)=>E[b][k]!==E[j][a.length]))continue;permutations([...a,k])}}permutations([]);if(!eq(group,doc.actions)||group.length!==4)fail("complete automorphism group");
 const verts=ids.map(k=>T.simplices[k].map(i=>P.vertices[i].map(BigInt)));
 const normals=ids.map(k=>facets(k,P,T).map(v=>v.map(BigInt)));
 let endpointChecks=0;for(const k of ids)for(let i=0;i<10;i++)for(let j=0;j<10;j++){const a=dot(normals[k][i],verts[k][j]);if(i===j?a<=0n:a!==0n)fail("simplex dual "+k);endpointChecks++;}
 let tests=0,strictImages=0;const edges=[];for(const w of doc.strict_witnesses){
   const weights=w.positive_weights.map(BigInt);if(weights.length!==10||weights.some(b=>b<=0n)||w.source!==w.image_cells[0])fail("source weights");
   const original=Array.from({length:10},(_,j)=>weights.reduce((s,v,k)=>s+v*verts[w.source][k][j],0n));
   for(let g=0;g<4;g++){const image=group[g].map(i=>original[i]),expected=w.image_cells[g];let closed=[];for(const id of ids){tests++;const values=normals[id].map(n=>dot(n,image));if(values.every(x=>x>=0n))closed.push(id);if(id===expected){if(values.some(x=>x<=0n))fail("strict interior");strictImages++;}}
     if(!eq(closed,[expected]))fail("point also covered by a different simplex");}
   const labels=[...new Set(w.image_cells)].sort((a,b)=>a-b);if(!eq(labels,w.labels)||labels.some(x=>!un.includes(x)))fail("witness set");edges.push(labels);
 }
 const prior=new Set(doc.previously_excluded_geometric_cells);const key=s=>s.slice().sort((a,b)=>a-b).join(",");
 function minHits(ordinary){let cap=Infinity,best=new Set(),seen=new Set();function search(c){let s=key([...c]);if(c.size>cap||seen.has(s))return;seen.add(s);let options=edges.filter(e=>!e.some(k=>c.has(k))).map(e=>e.filter(k=>!ordinary||!prior.has(k))).sort((a,b)=>a.length-b.length);
     if(!options.length){if(c.size<cap){best.clear();cap=c.size}best.add(s);return}
     for(const k of options[0])search(new Set([...c,k]));}search(new Set());return [...best].sort();}
 const wide=minHits(false),ordinary=minHits(true);if(!eq(wide,doc.minimum_unrestricted.map(key).sort())||!eq(ordinary,doc.minimum_ordinary.map(key).sort()))fail("minimum hitting sets");
 return {source_simplices:1006,integer_dual_basis_checks:endpointChecks,strict_witness_points:edges.length,strict_images:strictImages,closed_simplex_membership_tests:tests,minimum_unrestricted:wide,minimum_ordinary:ordinary,max_positive_barycentric_weight:Math.max(...doc.strict_witnesses.flatMap(w=>w.positive_weights))};
}

const names=process.argv.slice(2);
if (names.length!==3) throw Error('Usage: node verify.mjs polytope.json triangulation.json native-960.json');
const doc=JSON.parse(fs.readFileSync(fileURLToPath(new URL('witnesses.json',import.meta.url)),'utf8'));
function bound(path,pin){
  const bytes=fs.readFileSync(path);
  const blob=createHash('sha1').update('blob '+bytes.length).update(Uint8Array.of(0)).update(bytes).digest('hex');
  if(blob!==pin.git)throw Error('Git object mismatch for '+path);
  if(pin.sha256&&createHash('sha256').update(bytes).digest('hex')!==pin.sha256)throw Error('SHA256 mismatch for '+path);
  return JSON.parse(bytes.toString('utf8'));
}
const P=bound(names[0],doc.inputs.polytope),T=bound(names[1],doc.inputs.triangulation),ledger=bound(names[2],doc.inputs.native_960);
console.log(JSON.stringify(verify(doc,P,T,ledger,facets),null,2));
