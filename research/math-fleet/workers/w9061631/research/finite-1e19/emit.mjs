import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
function makeRange19(template,scanner,dict,stats) {
  const bound=10n**19n,stride=8952879122460n,width=(bound/stride+256n)/256n*256n;
  const depth=width.toString(2).length, maxSize=Math.max(...dict.map(([a,d])=>10*a*a*d)),maxOffset=Math.max(...dict.map(t=>t[2]));
  if(dict.length!==stats.families || stats.unresolved!==0 || depth!==21 || maxSize>Number.MAX_SAFE_INTEGER) throw Error('Unexpected range certificate');
  let out=template.replaceAll('SierpinskiBitmapRange18','SierpinskiBitmapRange19').replaceAll('SierpinskiFiniteRange18','SierpinskiFiniteRange19')
    .replaceAll('SierpinskiTypeIRange18','SierpinskiTypeIRange19').replaceAll('SierpinskiRangeEighteen','SierpinskiRangeNineteen')
    .replaceAll('10^18','10^19').replaceAll('1,684 explicit',dict.length.toLocaleString('en-US')+' explicit')
    .replace('1,373,360 remaining',(stats.totalSurvivors-1).toLocaleString('en-US')+' remaining')
    .replace('The kernel recomputes each residue bitmap, its occupied positions and the covering','The kernel tests the occupied positions by recursive bisection and verifies the covering')
    .replace(/\b1000000000000000000\b/g,String(bound)).replace(/\b111872\b/g,String(width))
    .replace(/\b56406250\b/g,String(maxSize)).replace(/\b1345529\b/g,String(maxOffset))
    .replace(/private def families : List \(ℕ × ℕ × ℕ\) :=\s*\[[^\]]+\]/,
      'private def families : List (ℕ × ℕ × ℕ) :=\n  ['+dict.map(t=>'('+t.join(',')+')').join(',')+']');
  const n=out.indexOf('namespace SierpinskiBitmapRange19');
  const core=scanner.slice(scanner.indexOf('namespace SierpinskiOccupied'));
  out=out.slice(0,n)+core+'\n'+out.slice(n);
  let patterns=0;
  out=out.replace(/^def pat(\d+) : BasisPattern := ⟨(\d+),(\d+),(\d+),0x[0-9a-f]+⟩$/gm,
    (_,name,qStr,maskStr,invStr)=>{
      const q=BigInt(qStr),mask=BigInt(maskStr),inv=BigInt(invStr);
      if(stride*inv%q!==1n)throw Error('Invalid inverse');
      let seed=0n;
      for(let i=0n;i<q;i++)seed|=((mask>>(stride*i%q))&1n)<<i;
      const nbits=width+q,copies=(nbits+q-1n)/q;
      const basis=seed*(((1n<<(q*copies))-1n)/((1n<<q)-1n))% (1n<<nbits);
      if((basis>>q)!==(basis% (1n<<width)))throw Error('Invalid repeated basis');
      patterns++;
      return 'def pat'+name+' : BasisPattern := ⟨'+q+','+mask+','+inv+',\n  ('+seed+' * ((2^'+(q*copies)+'-1) / (2^'+q+'-1))) % 2^'+nbits+'⟩';
    });
  const from=out.indexOf('/-- Read the highest set bit'),to=out.indexOf('def headMasks :',from);
  if(from<0||to<=from||patterns!==20)throw Error('Missing verifier');
  out=out.slice(0,from)+'def verified (r : ℕ) : Bool :=\n  SierpinskiOccupied.every (fun t => SierpinskiFiniteRange19.good (r+stride*t)) '+depth+' 0 (bitmap r)\n\n'+out.slice(to);
  const fromProof=out.indexOf('  have hv : bitmap r = bitMask'),toProof=out.indexOf('lemma scan_sound',fromProof);
  if(fromProof<0||toProof<=fromProof)throw Error('Missing old verifier soundness');
  out=out.slice(0,fromProof)+'  have cap : t < 2^('+depth+' : ℕ) := by\n    change t < '+width+' at ht\n    change t < '+(1n<<BigInt(depth))+'\n    omega\n'+
    '  have good := SierpinskiOccupied.sound (fun j => SierpinskiFiniteRange19.good (r+stride*j)) '+depth+' 0 (bitmap r) t cap hb hc\n'+
    '  simpa only [Nat.zero_add, ← heq] using good\n\n'+out.slice(toProof);
  if(/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(out))throw Error('Unexpected proof output');
  return out;
}
function splitModules(out) {
  const ns='SierpinskiBitmapRange19';
  const start=out.indexOf('private def residuesPart0 :'),end=out.indexOf('lemma append_scans');
  if(start<0||end<=start)throw Error('Cannot locate the checked partitions');
  const proofs=out.slice(start,end).split(/(?=private def residuesPart\d+ :)/).filter(s=>s.trim());
  if(proofs.length!==120)throw Error('Unexpected prefix partition count');
  const base=out.slice(0,start).replace('private def families','def families').replace('private def fits','def fits')+'end '+ns+'\n';
  const modules={'Base.lean':base},parts=[];
  for(let i=0;i<proofs.length;i+=2){
    const name='Part'+String(i/2).padStart(2,'0');
    parts.push(name);
    modules[name+'.lean']='import SierpinskiCompute19.Base\n\n/-! Partition '+name+' of the kernel-checked Sierpiński 10^19 covering proof. -/\n\nnamespace '+ns+'\n\n'+proofs.slice(i,i+2).join('')
      .replaceAll('private def residuesPart','def residuesPart').replaceAll('private theorem checkedPart','theorem checkedPart')+'end '+ns+'\n';
  }
  modules['Result.lean']=parts.map(n=>'import SierpinskiCompute19.'+n).join('\n')+'\n\n/-! Combined Sierpiński 10^19 covering theorem and ordered witness assembly. -/\n\nnamespace '+ns+'\n\n'+out.slice(end);
  return modules;
}


const hash=s=>createHash('sha256').update(s).digest('hex');
const [mode,...p]=process.argv.slice(2);
if(mode==='generate'&&p.length===5){
  const [ref,scanner,bank,summary]=p.slice(0,4).map(f=>readFileSync(f,'utf8'));
  if(hash(ref)!=='e4b21e83851797c74cf28b4e7172cd3f91b27801ccbb94149be058ce7229acae')throw Error('Wrong 10^18 template');
  const out=makeRange19(ref,scanner,JSON.parse(bank),JSON.parse(summary));
  if(hash(out)!=='de2ebcce466c0d3067b20874935cb575e9f3cc555ce3058ccfc798cfdfc45813')throw Error('Wrong generated 10^19 source');
  writeFileSync(p[4],out);
}else if(mode==='split'&&p.length===2){
  const source=readFileSync(p[0],'utf8');if(hash(source)!=='de2ebcce466c0d3067b20874935cb575e9f3cc555ce3058ccfc798cfdfc45813')throw Error('Unrecognized proof');
  mkdirSync(p[1],{recursive:true});for(const [name,body] of Object.entries(splitModules(source)))writeFileSync(join(p[1],name),body);
}else throw Error('generate template scanner bank summary output, or split proof directory');
