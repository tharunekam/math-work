'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const sha=s=>crypto.createHash('sha256').update(s).digest('hex');
const read=n=>fs.readFileSync(path.join(__dirname,n+'.lean'),'utf8');
const body=s=>s.split('\n').filter(l=>!l.startsWith('import ')).join('\n').replace(/^private def /gm,'def ').trim();
function part(src,a,b){
 const lo=src.indexOf(a),hi=b?src.indexOf(b,lo):-1;if(lo<0||(b&&hi<0))throw Error('missing exact declaration boundary '+a);
 return src.slice(lo,b?hi:undefined).trim();
}
function render(id,input){
 const files={},old=n=>{const s=read(n);files[n]=sha(s);return s;};
 const parents=['module','prelude','public import Init.Data.Int.Basic','public import Init.Data.Int.Order',
  'public import Init.Data.List.Basic','public import Init.Data.List.Notation','public import Init.Data.List.FinRange',
  'public import Init.Data.Fin.Fold','public import Init.Data.Nat.Lemmas','public import Init.Data.List.BasicAux','public import Init.Tactics','','@[expose] public section',''];
 parents.push(body(old('RealRootCoverCore')),body(old('ConicParameterRootCover')),body(old('ConicPolynomialReduction')));
 const d=old('PhysicalConicCoordinateCore');parents.push('namespace Erdos132.ConicFrame','open Erdos132.RealRootCover (Coeffs)',
  part(d,'structure Diagram where','def denom ('),'end Erdos132.ConicFrame');
 const obs=old('ConicObserverPolynomials');parents.push('namespace Erdos132.ConicSpokes','open Erdos132.RealRootCover (Coeffs add mul)',
  part(obs,'def qp (','def xNumerator ('),'end Erdos132.ConicSpokes');
 const pr=old('ConicObserverPruningInputs');parents.push('namespace Erdos132.ConicForest','open Erdos132.RealRootCover (Coeffs sub)',
  'open Erdos132.ConicFrame (Diagram hue)',part(pr,'inductive Blocker where','def properBlocker :'),
  part(old('ConicObserverDecisionTree'),'abbrev Leaf :=','inductive Tree where'),'end Erdos132.ConicForest');
 parents.push(body(old('ConicGenericLocationCore')),body(old('ConicGenericFourPoints')),body(old('ConicGenericBank')));
 const co=old('PhysicalConicCoordinatePackets');parents.push('namespace Erdos132.ConicGram.Cases','open Erdos132.ConicFrame',
  part(co,'def c'+id+' : Diagram :=','theorem c'+id+'_normalized'),'end Erdos132.ConicGram.Cases');
 const generated=['ConicParameterRoots','ConicGenericGuards','ConicGenericLocations','ConicGenericFour','ConicGenericBank'];
 for(const prefix of generated){const n=prefix+id,raw=fs.readFileSync(path.join(input,n+'.lean'),'utf8');files[n]=sha(raw);
  parents.push(body(raw));}
 return {source:parents.join('\n\n')+'\n',files};
}
module.exports=render;
if(require.main===module){
 const [input,output]=process.argv.slice(2);if(!input||!output)throw Error('supply a generated input directory and an output directory');
 fs.mkdirSync(output,{recursive:true});const manifest={};
 for(const id of ['0001','0104','0349','0583','0693','0750','1672','3702','3746']){
  const {source,files}=render(id,input),module='MinimalGenericCramer'+id;
  fs.writeFileSync(path.join(output,module+'.lean'),source);manifest[module]={inputs:files,sha256:sha(source)};
 }
 fs.writeFileSync(path.join(output,'generic-exact-declarations.json'),JSON.stringify(manifest)+'\n');
}
