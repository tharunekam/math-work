import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function verifyPositiveTemplates(rows,cert,F){
 const masks=Array.from({length:8192},(_,m)=>m),V=rows.map((_,i)=>i),vertices=m=>V.filter(i=>m>>i&1);
 const unresolved=masks.filter(m=>!F.maximal.some(e=>(e.support&m)===m));
 if(unresolved.length!==120||JSON.stringify(unresolved)!==JSON.stringify(cert.maps.map(x=>x.support)))throw Error('Original F3 complement');
 const counts={},totalEdges={},supports={};
 for(const q of cert.maps){
   let A=vertices(q.support),B=vertices(q.target),dest=new Set(q.images);
   if(!cert.templates.includes(q.target)||B.length!==dest.size||!B.every(i=>dest.has(i))||A.length!==q.images.length)throw Error('Surjection');
   for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)if(rows[A[i]]>>A[j]&1){
      if(!(rows[q.images[i]]>>q.images[j]&1))throw Error('Edge collapse');
      totalEdges[q.target]=(totalEdges[q.target]||0)+1;
   }
   counts[q.target]=(counts[q.target]||0)+1; supports[A.length]=(supports[A.length]||0)+1;
 }
 const templates=cert.templates.map(m=>({mask:m,vertices:vertices(m),edges:vertices(m).reduce((a,i)=>a+vertices(m).filter(j=>j>i&&(rows[i]>>j&1)).length,0),covers:counts[m]}));
 if(templates.reduce((a,m)=>a+m.covers,0)!==120||templates.length!==6)throw Error('Target count');
 return {original_vertices:V.length,unresolved_supports:unresolved.length,size_counts:supports,templates,original_edge_checks:totalEdges};
}

const read=n=>readFileSync(new URL(n,import.meta.url),'utf8'),sha=s=>createHash('sha256').update(s).digest('hex');
const g=read('../../../c00-sharpness/C00PrimitiveGuard.lean'),f=read('andrasfai-supports.json'),c=read('six-positive-templates.json');
if(sha(g)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b'||sha(f)!=='bb1f731696054d8f2d23ef61f07866f7439e2485b228051b88be70610eb47b8d'||sha(c)!=='aef2a43e97b270eb444249b27778abcf1e142812c03dc41b444f74a767cf199d')throw Error('Source binding');
const rows=[...g.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| \d+ => (\d+)/g)].map(m=>Number(m[1]));
const result=verifyPositiveTemplates(rows,JSON.parse(c),JSON.parse(f));
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read('six-positive-verdict.json'))))throw Error('Returned theorem scope');
console.log(JSON.stringify(result,null,2));
