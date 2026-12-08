import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
const [pFile,tFile,fFile,sFile,dir]=process.argv.slice(2);
if(!dir)throw Error('node emit-router.mjs polytope.json triangulation.json certificate.json span-data.json OUTPUT');
const read=p=>JSON.parse(fs.readFileSync(p)),sha=s=>createHash('sha256').update(s).digest('hex');
const P=read(pFile),T=read(tFile),F=read(fFile),S=read(sFile);
fs.mkdirSync(dir,{recursive:true});
const put=(name,source)=>fs.writeFileSync(path.join(dir,name),source);
const rawBytes=s=>Buffer.byteLength(s);
function emit(P,T,F,S,put,rawBytes,sha,assert) {
 const V=P.vertices,H=P.constraints,cache=new Map(),spans=new Map(S.nodes.map(n=>[n.face,n])),nodes=new Map(F.nodes.map(n=>[n.face,n]));
 const vec=xs=>'!['+xs.map(x=>Array.isArray(x)?vec(x):String(x)).join(',')+']';
 const arr=xs=>'#['+xs.join(',')+']',f=n=>'Fin '+n,rule='by decide +kernel';
 const by=(proof)=>'('+proof+')',here='W9061605Reflection',where='namespace '+here+'\nopen scoped BigOperators\nopen W160ClosedMesh W160FaceFan W160MeshNodes W160SpanBasis W160SpanIntegers W160IntegerNode\n';
 const options='set_option maxRecDepth 100000\nset_option maxHeartbeats 12000000\n';
 const manifest=[],emit=(name,source)=>{put(name+'.lean',source);manifest.push({module:name,bytes:rawBytes(source),sha256:sha(source)});};
 const top3='import IntegerNode\n'+options+'\n'+where;
 emit('ArchivedMesh',top3+
   'abbrev X := Fin 7\nabbrev U := Fin '+V.length+'\nabbrev H := Fin '+H.length+'\n'+
   'def vertices : U → X → ℤ := '+vec(V)+'\ndef rows : H → X → ℤ := '+vec(H)+'\n'+
   'def chart (i : U) : X → ℝ := point (vertices i)\n'+
   'def good (w : X → ℝ) : Prop := ∀ h, 0 ≤ row w (point (rows h))\n'+
   'def cellArray : Array (X → U) := '+arr(T.simplices.map(vec))+'\n'+
   'def archived (k : Fin '+T.simplices.length+') : X → U := cellArray[k.val]!\n'+
   'theorem vertex_mass : ∀ i : U, (∑ x, vertices i x) = (60:ℤ) := '+rule+'\n'+
   'theorem vertices_ok : ∀ (i : U) (h : H), 0 ≤ dot (vertices i) (rows h) := '+rule+'\nend '+here+'\n');
 const order=[...F.nodes].sort((a,b)=>a.dimension-b.dimension||(BigInt('0x'+a.face)<BigInt('0x'+b.face)?-1:1));
 const index=new Map(order.map((n,i)=>[n.face,i])), nm=k=>('000'+k).slice(-3);
 function unit(n){
   const z=spans.get(n.face),k=nm(index.get(n.face)),B='basis'+k,Out='out'+k,C='cover'+k,bb=z.basis,nb=bb.length;
   let body='def '+B+' : Fin '+nb+' → U := '+vec(bb)+'\n';
   if(n.opposite){
     body+='def '+Out+' : List (List U) := [List.ofFn '+B+']\n'+
       'theorem '+C+' (w : X → ℝ) (hw : w ∈ space vertices '+B+') (hv : good w) : Located chart '+Out+' w :=\n'+
       '  terminal vertices rows '+B+' ('+vec(n.opposite)+' : Fin '+nb+' → H) ('+rule+') w hw hv\n';
     return body;
   }
   const nc=n.children.length,nf=n.facets.length,m=nb-1,fc='fs'+k,idx='ix'+k,cb='cb'+k,out='children'+k;
   const childIds=n.children.map(([_,key])=>nm(index.get(key))),jlookup=new Map(n.children.map(([r,_],j)=>[r,j]));
   const facToChild=n.facets.map(r=>jlookup.get(r)??0),cs=z.children.map(([_,key,rs],j)=>{assert.equal(key,n.children[j][1]);return rs;});
   const chartTypes='Fin '+nc+' → Fin '+nb,ds='dd'+k,du='du'+k,kd='kd'+k,ka='ka'+k,ku='ku'+k;
   const nums=n.duals.map(([_,co])=>n.facets.map(f=>Number(co.find(([r])=>r===f)?.[1]??0)));
   body+='def '+fc+' : Fin '+nf+' → H := '+vec(n.facets)+'\n'+
    'def '+idx+' : Fin '+nf+' → Fin '+nc+' := '+vec(facToChild)+'\n'+
    'def '+cb+' : Fin '+nc+' → Fin '+m+' → U := '+vec(childIds.map(i=>'basis'+i))+'\n'+
    'def '+out+' : Fin '+nc+' → List (List U) := '+vec(childIds.map(i=>'out'+i))+'\n'+
    'def '+ds+' : H → ℕ := '+vec(n.duals.map(([d])=>d))+'\n'+
    'def '+du+' : H → Fin '+nf+' → ℕ := '+vec(nums)+'\n'+
    'def '+kd+' : '+chartTypes+' → ℕ := '+vec(cs.map(rs=>rs.map(r=>r[0])))+'\n'+
    'def '+ka+' : '+chartTypes+' → ℤ := '+vec(cs.map(rs=>rs.map(r=>r[1][0])))+'\n'+
    'def '+ku+' : '+chartTypes+' → Fin '+m+' → ℤ := '+vec(cs.map(rs=>rs.map(r=>r[1].slice(1))))+'\n'+
    'def '+Out+' : List (List U) := output ('+n.apex+' : U) '+out+'\n'+
    'theorem '+C+' (w : X → ℝ) (hw : w ∈ space vertices '+B+') (hv : good w) : Located chart '+Out+' w := by\n'+
    '  apply W160IntegerNode.internal vertices rows '+B+' ('+n.apex+' : U) '+fc+' '+idx+' '+cb+' '+out+
    ' '+z.apexCoords[0]+' ('+vec(z.apexCoords[1])+' : Fin '+nb+' → ℤ) ('+rule+') (vertices_ok _) ('+rule+')\n'+
    '    '+ds+' '+du+' ('+rule+') '+kd+' '+ka+' '+ku+' ('+rule+') ('+rule+') _ w hw hv\n'+
    '  intro j\n  fin_cases j\n'+childIds.map(i=>'  · exact cover'+i).join('\n')+'\n';
   return body;
 }
 let past=['ArchivedMesh'];
 for(let level=0;level<10;level++){
   const group=order.filter(n=>n.dimension===level);if(!group.length)continue;
   let blocks=[],part=[],sz=0;
   function close(){if(!part.length)return;const na='FaceLayer'+level+'Part'+String(blocks.length).padStart(2,'0');emit(na,past.map(x=>'import '+x).join('\n')+'\n'+options+'\n'+where+part.join('\n')+'\nend '+here+'\n');blocks.push(na);part=[];sz=0;}
   for(const n of group){const x=unit(n);if(sz+x.length>42000)close();part.push(x);sz+=x.length;}close();
   const na='FaceLayer'+level;emit(na,blocks.map(x=>'import '+x).join('\n')+'\n');past=[na];
 }
 const key=nm(index.get(F.root)),root=nodes.get(F.root),z=spans.get(F.root),raw=[];
 function expand(n,stack){if(n.opposite){raw.push(stack.concat(n.vertices));return;}for(const [_,k]of n.children)expand(nodes.get(k),stack.concat(n.apex));}
 expand(root,[]);assert.equal(raw.length,T.simplices.length);
 const canon=new Map(T.simplices.map((x,k)=>[[...x].sort((a,b)=>a-b).join(','),k])),matches=raw.map(v=>canon.get([...v].sort((a,b)=>a-b).join(',')));
 assert(matches.every(Number.isSafeInteger)&&new Set(matches).size===T.simplices.length);
 const fin='Fin '+T.simplices.length;
 const glue='import '+past[0]+'\nimport ConeCovers\nimport RouterFinal\n'+options+'\n'+where+
   'def topDen : X → ℕ := '+vec(S.top.map(r=>r[0]))+'\n'+
   'def topNum : X → Fin '+z.basis.length+' → ℤ := '+vec(S.top.map(r=>r[1]))+'\n'+
   'theorem topSpan (w : X → ℝ) : w ∈ space vertices basis'+key+' := by\n'+
   '  apply from_all_axes\n  intro i\n  apply in_span (fun x => if x=i then (1:ℤ) else 0) (fun j => vertices (basis'+key+' j)) (topDen i) (topNum i)\n'+
   '  · exact (by decide +kernel : ∀ k : X, 0 < topDen k) i\n'+
   '  · exact (by decide +kernel : ∀ (k x : X), (topDen k : ℤ)*(if x=k then 1 else 0) = ∑ j, topNum k j * vertices (basis'+key+' j) x) i\n'+
   'def assignments : List ('+fin+') := '+arr(matches).concat('.toList')+'\n'+
   'theorem linked : W160RouterFinal.links archived out'+key+' assignments = true := '+rule+'\n'+
   'theorem heavy_mesh (w : X → ℝ) (hr : good w) (hw : (∑ x, w x) = 1) :\n'+
   '    ∃ k : '+fin+', W160Subdivision.Covers (fun j x => (vertices (archived k j) x : ℝ)/60) w := by\n'+
   '  exact W160RouterFinal.finish vertices archived vertex_mass linked w hw (cover'+key+' w (topSpan w) hr)\n'+
   'end '+here+'\n\n#print axioms '+here+'.heavy_mesh\n';
 emit('HeavyMesh',glue);
 const codes=V.map(v=>v.reduce((a,x,i)=>a+(BigInt(x)*256n << BigInt(14*i)),0n).toString());
 return {moduleCount:manifest.length,nodes:order.length,archives:matches.length,modules:manifest};

}
const result=emit(P,T,F,S,put,rawBytes,sha,assert);
fs.writeFileSync(path.join(dir,'modules.json'),JSON.stringify(result,null,2)+'\n');console.log(JSON.stringify({modules:result.moduleCount,leanBytes:result.leanBytes,nodes:result.nodes,archives:result.archives}));
