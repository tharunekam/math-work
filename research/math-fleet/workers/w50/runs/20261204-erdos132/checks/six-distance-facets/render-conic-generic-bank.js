'use strict';
const {guardFactory}=require('./certify-generic-conic-locations.js');
const list=(xs,show=String)=>'['+xs.map(show).join(',')+']';
const prefix=(s,n)=>s+String(n).padStart(3,'0');
const code=word=>[...word].reduce((k,h,i)=>k+Number(h)*6**i,0);
function emit(family,diagram,factors){
 const id=String(family.idx).padStart(4,'0'),namespace='Erdos132.ConicGeneric.Bank'+id,
  check=guardFactory(diagram,factors),ws=[],routes=[],generic=diagram.stars.filter(r=>r.p===null),
  positions=new Map(generic.map((r,index)=>[r.word,index])),byPolynomial=new Map();
 for(const r of diagram.stars){
   if(r.p===null){routes.push({code:code(r.word),p:[],kind:'chart',index:positions.get(r.word)});continue;}
   const key=r.p.join(',');if(!byPolynomial.has(key)){byPolynomial.set(key,ws.length);ws.push(check(r.p.map(BigInt)));}
   routes.push({code:code(r.word),p:r.p,kind:'exceptional',index:byPolynomial.get(key)});
 }
 if(new Set(routes.map(r=>r.code)).size!==routes.length)throw Error('duplicate spoke word');
 // The Cramer list follows the historical generic-star order; verify before emitting indices.
 const {rows}=require('./audit-conic-generic-locations.js')(family,diagram);
 if(rows.length!==generic.length||rows.some((r,i)=>r.word!==generic[i].word))throw Error('generic chart order differs');
 const witness=r=>'⟨'+[list(r.p),r.scaleFactor,list(r.parts,z=>'⟨'+[list(z.factor),z.blocker,list(z.quotient)].join(',')+'⟩'),'[]','[1]'].join(',')+'⟩';
 const src=['import ConicGenericBank','import ConicGenericGuards'+id,'import ConicGenericLocations'+id,'',
  'set_option maxHeartbeats 0','set_option maxRecDepth 100000','namespace '+namespace,
  'open Erdos132.ConicGeneric','open Erdos132.ConicReduction',''];
 ws.forEach((r,i)=>src.push('private def '+prefix('w',i)+' : Reduction := '+witness(r)));
 src.push('','def witnesses : List Reduction := '+list(ws.map((_,i)=>prefix('w',i))),'');
 routes.forEach((r,i)=>src.push('private def '+prefix('r',i)+' : Routed := (('+r.code+','+list(r.p)+'),.'+r.kind+' '+r.index+')'));
 src.push('','def rows : List Routed := '+list(routes.map((_,i)=>prefix('r',i))),'',
  'theorem graded : dispatch Erdos132.ConicGeneric.F'+id+'.excluded Erdos132.ConicGeneric.Locations'+id+'.sites witnesses rows=true := by decide','',
  'end '+namespace,'#print axioms '+namespace+'.graded','');
 return {source:src.join('\n'),sites:generic.length,words:routes.length,witnesses:ws.length,identities:ws.reduce((s,w)=>s+w.parts.length,0)};
}
module.exports=emit;
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),
  fspec=read('seven-five-family-conics.json'),charts=read('seven-five-conic-stars.json'),generic=read('seven-five-generic-conic-closure.json'),
  special=read('seven-five-special-conic-closure.json'),cover=require('./certify-all-real-conic-parameters.js'),out=process.argv[2];
 if(!out)throw Error('output directory required');fs.mkdirSync(out,{recursive:true});
 const count=[];for(const f of fspec){const d=charts.find(c=>c.idx===f.idx),i=generic.find(c=>c.idx===f.idx),j=special.find(c=>c.idx===f.idx),
   {source,...counts}=emit(f,d,cover(i,j));fs.writeFileSync(path.join(out,'ConicGenericBank'+String(f.idx).padStart(4,'0')+'.lean'),source);count.push({idx:f.idx,...counts});}
 console.log(JSON.stringify(count));
}
