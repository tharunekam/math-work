function compactDirichlet(source) {
  const ns='EuclideanMidpointRigidity.Jet.DirichletTables';
  const start=source.indexOf('namespace '+ns), finish=source.indexOf('end '+ns,start);
  if(start<0||finish<0)throw Error('Dirichlet namespace missing');
  const numOptions='set_option maxHeartbeats 5000000 in\nset_option maxRecDepth 100000 in\n';
  const original=source.slice(start,finish);
  const div=original.indexOf('private theorem force2_prefix');
  if(div<0)throw Error('prefix certificate missing');
  const data=original.slice(0,div).replaceAll(numOptions,'');
  const chunks=[data,'private def prefix (negative : Bool) (n : Nat) := (paths negative).take n\n',
    'private def extend (negative : Bool) (p : List TimePolynomial) (n : Nat) :=\n  p ++ [dirichlet (forcing (withSign negative 1) p n)]\n'];
  for(let n=2;n<=6;n++){
    chunks.push(numOptions+'private theorem prefix_force_'+n+' (negative : Bool) :\n    forcing (withSign negative 1) (prefix negative '+n+') '+n+' = force'+n+' negative := by\n  cases negative <;> decide +kernel\n');
    chunks.push('private theorem extend_'+n+' (negative : Bool) :\n    extend negative (prefix negative '+n+') '+n+' = prefix negative '+(n+1)+' := by\n  unfold extend\n  rw [prefix_force_'+n+']\n  rfl\n');
  }
  chunks.push('private theorem paths_checked (negative : Bool) :\n    signedPaths (withSign negative 1) = paths negative := by\n  change [2,3,4,5,6].foldl (extend negative) (prefix negative 2) = _\n  rw [List.foldl_cons, extend_2, List.foldl_cons, extend_3, List.foldl_cons, extend_4,\n    List.foldl_cons, extend_5, List.foldl_cons, extend_6]\n  rfl\n');
  const pos=original.indexOf('private def boundaryTest');
  let certificates=original.slice(pos);
  for(let n=2;n<=6;n++){
    const first='  have hindex : ((paths negative)['+n+']?).getD [] = path'+n+' negative :=';
    const i=certificates.indexOf(first),j=certificates.indexOf('  simp only',i);
    if(i<0||j<0)throw Error('index proof '+n);
    certificates=certificates.slice(0,i)+first+' rfl\n'+certificates.slice(j);
  }
  chunks.push(certificates);
  return source.slice(0,start)+chunks.join('\n')+source.slice(finish);
}
const fs = require('node:fs');
const crypto = require('node:crypto');
const [file, output, pureInput, pureOutput] = process.argv.slice(2);
if (!file || !output) throw Error('Usage: node compact_dirichlet.cjs F7.lean compact.lean [FullSignedDirichlet.lean CompactDirichletCheck.lean]');
const source = fs.readFileSync(file,'utf8');
const sha = input => crypto.createHash('sha256').update(input).digest('hex');
if (sha(source) !== 'd9e1a10605d4cb0739713ec60be6aec48caf1e33eadf636eadd1cc26ca6e99a8') throw Error('F7 checksum mismatch');
const compact = compactDirichlet(source);
fs.writeFileSync(output,compact);
if (pureInput && pureOutput) {
  const pure=fs.readFileSync(pureInput,'utf8');
  const tag='namespace EuclideanMidpointRigidity.Jet.DirichletTables';
  const end='end EuclideanMidpointRigidity.Jet.DirichletTables';
  const start=compact.indexOf(tag), stop=compact.indexOf(end,start)+end.length;
  fs.writeFileSync(pureOutput,pure.slice(0,pure.indexOf(tag))+compact.slice(start,stop)+'\n');
}
console.log(JSON.stringify({input:sha(source), output:sha(compact), input_bytes:Buffer.byteLength(source), output_bytes:Buffer.byteLength(compact)},null,2));
