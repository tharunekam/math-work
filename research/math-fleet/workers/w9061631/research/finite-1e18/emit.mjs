import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
function emitEighteen(reference, leaf, dict) {
  const bound=10n**18n, stride=8952879122460n;
  const width=Number((bound/stride+256n)/256n*256n);
  const maxSize=Math.max(...dict.map(([a,d])=>10*a*a*d));
  const maxOffset=Math.max(...dict.map(t=>t[2]));
  if(dict.length!==1684 || maxSize!==56406250 || maxOffset!==1345529)throw Error('Dictionary integrity');
  const declarations=leaf.slice(leaf.indexOf('namespace SierpinskiTypeI\n'),leaf.indexOf('theorem OMA.solution'));
  if(!declarations.includes('theorem ordered_window'))throw Error('Missing ordered witness theorem');
  let out=(reference+'\n'+declarations)
    .replaceAll('SierpinskiBitmapRange17','SierpinskiBitmapRange18')
    .replaceAll('SierpinskiFiniteRange17','SierpinskiFiniteRange18')
    .replaceAll('SierpinskiTypeI','SierpinskiTypeIRange18')
    .replaceAll('SierpinskiRangeSeventeen','SierpinskiRangeEighteen')
    .replaceAll('10^17','10^18').replaceAll('136,896','1,373,360').replace('859 explicit','1,684 explicit')
    .replace(/\b100000000000000000\b/g,String(bound)).replace(/\b11264\b/g,String(width))
    .replace(/\b56121610\b/g,String(maxSize)).replace(/\b491934\b/g,String(maxOffset))
    .replace('collectPositions 32 (bitmap r)','collectPositions 128 (bitmap r)')
    .replace(/private def families : List \(ℕ × ℕ × ℕ\) :=\s*\[[^\]]+\]/,
      'private def families : List (ℕ × ℕ × ℕ) :=\n  ['+dict.map(t=>'('+t.join(',')+')').join(',')+']');
  let patterns=0;
  out=out.replace(/^def pat(\d+) : BasisPattern := ⟨(\d+),(\d+),(\d+),0x[0-9a-f]+⟩$/gm,
    (_,name,qStr,maskStr,invStr)=>{
      const q=BigInt(qStr),mask=BigInt(maskStr),inv=BigInt(invStr);
      if(stride*inv%q!==1n)throw Error('Invalid inverse');
      let seed=0n;
      for(let i=0n;i<q;i++)seed|=((mask>>(stride*i%q))&1n)<<i;
      const nbits=BigInt(width)+q, copies=(nbits+q-1n)/q;
      const basis=seed*(((1n<<(q*copies))-1n)/((1n<<q)-1n)) & ((1n<<nbits)-1n);
      if((basis>>q)!==(basis&((1n<<BigInt(width))-1n)))throw Error('Invalid repeated basis');
      patterns++;
      return 'def pat'+name+' : BasisPattern := ⟨'+q+','+mask+','+inv+',0x'+basis.toString(16)+'⟩';
    });
  if(patterns!==20||/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(out))throw Error('Unexpected proof output');
  return out;
}
function splitModules(out) {
  const ns='SierpinskiBitmapRange18';
  const start=out.indexOf('private def residuesPart0 :'),end=out.indexOf('lemma append_scans');
  if(start<0||end<=start)throw Error('Cannot locate the checked partitions');
  const proofs=out.slice(start,end).split(/(?=private def residuesPart\d+ :)/).filter(s=>s.trim());
  if(proofs.length!==120)throw Error('Unexpected prefix partition count');
  const base=out.slice(0,start).replace('private def families','def families').replace('private def fits','def fits')+'end '+ns+'\n';
  const modules={'Base.lean':base},parts=[];
  for(let i=0;i<proofs.length;i+=5){
    const name='Part'+String(i/5).padStart(2,'0');
    parts.push(name);
    modules[name+'.lean']='import SierpinskiCompute18.Base\n\n/-! Partition '+name+' of the kernel-checked Sierpiński 10^18 covering proof. -/\n\nnamespace '+ns+'\n\n'+proofs.slice(i,i+5).join('')
      .replaceAll('private def residuesPart','def residuesPart').replaceAll('private theorem checkedPart','theorem checkedPart')+'end '+ns+'\n';
  }
  modules['Result.lean']=parts.map(n=>'import SierpinskiCompute18.'+n).join('\n')+'\n\n/-! Combined Sierpiński 10^18 covering theorem and ordered witness assembly. -/\n\nnamespace '+ns+'\n\n'+out.slice(end);
  return modules;
}

function minimalSeek(source,depth){const needle="private def collectPositions :";const old="let i := Nat.log2 bits";if(source.split(needle).length!==2 || source.split(old).length!==2)throw Error("Unrecognized index scanner");return source.replace(needle,"def seekTop (bits : Nat) : Nat → Nat → Nat\n  | 0, acc => acc\n  | steps+1, acc =>\n    let trial := acc + (1 <<< steps)\n    if bits >>> trial = 0 then seekTop bits steps acc else seekTop bits steps trial\n\n"+needle).replace(old,"let i := seekTop bits "+depth+" 0")}


const hash=s=>createHash('sha256').update(s).digest('hex');
const [mode,...paths]=process.argv.slice(2);
if(mode==='generate'&&paths.length===4){
  const root=readFileSync(paths[0],'utf8'),leaf=readFileSync(paths[1],'utf8');
  if(hash(root)!=='972c149e2d385ba5bf3ead79f34c0002b24b30e75f7df2b085234e11b803f5e1'||hash(leaf)!=='d1410c2743e521c979eb963606faee29f120d9ed12c981c875c20ec181677823')throw Error('Unexpected reference source');
  const proof=minimalSeek(emitEighteen(root,leaf,JSON.parse(readFileSync(paths[2],'utf8'))),17);
  if(hash(proof)!=='e4b21e83851797c74cf28b4e7172cd3f91b27801ccbb94149be058ce7229acae')throw Error('Unexpected generated proof');
  writeFileSync(paths[3],proof);
}else if(mode==='split'&&paths.length===2){
  const source=readFileSync(paths[0],'utf8');
  if(!['66c3b5bb855041087e3ad450815b9f8ee963b76d8afcdfc81e8b62672a7df68d','e4b21e83851797c74cf28b4e7172cd3f91b27801ccbb94149be058ce7229acae'].includes(hash(source)))throw Error('Incorrect source digest');
  mkdirSync(paths[1],{recursive:true});
  for(const [name,body] of Object.entries(splitModules(source)))writeFileSync(join(paths[1],name),body);
}else throw Error('generate <reference> <leaf> <dictionary> <output>, or split <proof> <directory>');
