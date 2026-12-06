#!/usr/bin/env node
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
const here=path.dirname(fileURLToPath(import.meta.url));
const [repository,dest,...extra]=process.argv.slice(2);
if(!repository||!dest||extra.length)throw Error('usage: node emit-variants.mjs PATH_TO_MATH_WORK OUTPUT_DIRECTORY');
const ref='2529be582a06b69ba471ca8da2b09d0a2a23a1a7',geometry='33334d0964312d7150f69a3bd18124ceb5e2d5ef';
const area='research/math-fleet/workers/w160/vega16/ten/';
const c=JSON.parse(fs.readFileSync(path.join(here,'certificate.json'),'utf8'));
const bindings=JSON.parse(fs.readFileSync(path.join(here,'lean-inputs.json'),'utf8'));
const sha=data=>createHash('sha256').update(data).digest('hex');
const git=data=>createHash('sha1').update('blob '+data.length+'\0').update(data).digest('hex');
function get(ref,name,oid) {
  const bytes=execFileSync('git',['-C',repository,'cat-file','blob',ref+':'+area+name]);
  if(git(bytes)!==oid)throw Error(name);
  return bytes.toString('utf8');
}
const P=JSON.parse(get(geometry,'polytope.json',c.geometry.poly));
const T=JSON.parse(get(geometry,'triangulation.json',c.geometry.tri));
const mesh=get(ref,'geometric-991/MeshFifteen.lean','4e2b9d448ade084bb6271c63a50db8b15f502261');
const assembly=get(ref,'geometric-991/FifteenAssembly.lean','1471af4518152eb3c6345b580615d37297e7bd71');
function emit(c, poly, tri, baseMesh, baseAssembly, count) {
  const basis=count===978?c.ordinary_only_basis:c.minimum_basis;
  if(count!==978 && count!==971)throw Error('unknown bound');
  const labels=c.original_ids.filter(x=>!basis.includes(x));
  if(labels.length!==1006-count)throw Error('excluded cardinality');
  const vertices=[...new Set(labels.flatMap(i=>tri.simplices[i]))].sort((a,b)=>a-b);
  const coordinates=vertices.map(v=>poly.vertices[v]);
  const indices=labels.map(i=>tri.simplices[i].map(v=>vertices.indexOf(v)));
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
  const derived=c.normals.map(q=>{
    const left=coordinates.map(v=>dot(q,c.action.map(k=>v[k]))),right=coordinates.map(v=>dot(q,v));
    const src=indices.map(v=>v.every(k=>left[k]<=0)&&v.some(k=>left[k]<0));
    const dst=indices.map(v=>v.every(k=>right[k]>=0));
    return {q,left,right,src,dst};
  });
  const uncovered=new Set(labels.flatMap((_,i)=>labels.map((_,j)=>i*labels.length+j)));
  const selected=[],witness=labels.map(()=>labels.map(()=>-1));
  while(uncovered.size){
    let best=-1,cover=[];
    for(const [z,row] of derived.entries()){
      const cells=[...uncovered].filter(n=>row.src[Math.floor(n/labels.length)]&&row.dst[n%labels.length]);
      if(cells.length>cover.length){best=z;cover=cells;}
    }
    if(best<0)throw Error('insufficient separator rows');
    const n=selected.length;selected.push(derived[best]);
    for(const cell of cover){uncovered.delete(cell);witness[Math.floor(cell/labels.length)][cell%labels.length]=n;}
  }
  const lean=v=>Array.isArray(v)?'!['+v.map(lean).join(', ')+']':String(v);
  const arrays={labels,globalVertex:vertices,vertex:coordinates,indices,action:c.action,
    normal:selected.map(x=>x.q),witness,leftTable:selected.map(x=>x.left),rightTable:selected.map(x=>x.right)};
  let mesh=baseMesh.replace(/\/\-![\s\S]*?\-\//,'/-! Exact finite separation tables for '+labels.length+' original ten-class simplices. -/')
    .replaceAll('W160MeshFifteen','W160Mesh'+count)
    .replace('abbrev D := Fin 15','abbrev D := Fin '+labels.length)
    .replace('abbrev Vertex := Fin 24','abbrev Vertex := Fin '+vertices.length)
    .replace('abbrev N := Fin 12','abbrev N := Fin '+selected.length)
    .replace('of the fifteen','of the selected');
  for(const [name,data] of Object.entries(arrays)){
    const line=new RegExp('^((?:private )?def '+name+' : [^\\n]+? := )[^\\n]+$','m');
    if(!line.test(mesh))throw Error('missing finite field '+name);
    mesh=mesh.replace(line,(_,prefix)=>prefix+lean(data));
  }
  const assembly=baseAssembly.replaceAll('MeshFifteen','Mesh'+count)
    .replaceAll('W160FifteenAssembly','W160Assembly'+count).replaceAll('991',String(count))
    .replace(' ordinary sparse-half simplices',' selected sparse-half simplices').replaceAll('15-cell',String(labels.length)+'-cell').replaceAll('fifteen displayed','selected');
  if(mesh.includes('W160MeshFifteen')||assembly.includes('FifteenAssembly')||
     !assembly.includes('theorem sparse_of_'+count))throw Error('bad substitution');
  return {files:{['Mesh'+count+'.lean']:mesh,['Assembly'+count+'.lean']:assembly},
    cells:labels.length,vertices:vertices.length,normals:selected.length,comparisons:labels.length**2};
}
fs.mkdirSync(dest,{recursive:true});
for(const count of [978,971]){
  const result=emit(c,P,T,mesh,assembly,count);
  for(const [name,text] of Object.entries(result.files)){
    const bytes=Buffer.from(text);
    const expected=bindings[count].modules[name];
    if(bytes.length!==expected.bytes||git(bytes)!==expected.git||sha(bytes)!==expected.sha256)throw Error(name);
    const file=path.join(dest,name);
    if(fs.existsSync(file)){if(!fs.readFileSync(file).equals(bytes))throw Error('existing file differs: '+file);}
    else fs.writeFileSync(file,bytes,{flag:'wx'});
  }
}
