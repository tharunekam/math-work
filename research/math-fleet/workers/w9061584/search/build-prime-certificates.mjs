import {readFile, writeFile} from 'node:fs/promises';
import {join} from 'node:path';

const [action='--check', directory='formal/W9061584']=process.argv.slice(2);
if (!['--check','--write'].includes(action)) throw new Error('Use --check or --write');
const input=await readFile(join(directory,'SearchData.lean'),'utf8');
const dataPath=join(directory,'PrimeTableData.lean');
const blocksPath=join(directory,'PrimeTableBlocks.lean');
const data=await readFile(dataPath,'utf8');
const blocks=await readFile(blocksPath,'utf8');
const explicit=input.match(/def primes : Array ℕ := #\[\s*([\d,\s]+)\s*\]/);
if (!explicit) throw new Error('Could not locate source prime table');
const primes=explicit[1].match(/\d+/g).map(Number);
if (primes.length!==901 || primes.at(-1)!==7001) throw new Error('Unexpected table size');
const indices=new Map(primes.map((p,i)=>[p,i]));
const pages=[];
for (let q=0;q<=7001;q++) {
  let code=0;
  if (indices.has(q)) code=1024+indices.get(q);
  else if (q>=2) {
    code=primes.find(p=>q%p===0);
    if (!code || code>=q) throw new Error('Missing proper factor for '+q);
  }
  const page=Math.floor(q/64);
  pages[page]=(pages[page]??0n)|(BigInt(code)<<BigInt(11*(q%64)));
}
for (let q=2;q<=7001;q++) {
  const word=pages[Math.floor(q/64)];
  const code=Number((word>>BigInt(11*(q%64)))&2047n);
  const ok=code>=1024 ? primes[code-1024]===q : (1<code&&code<q&&q%code===0);
  if (!ok) throw new Error('Invalid packed certificate for '+q);
}

function pageTree(lo,hi,depth) {
  if (hi-lo===1) return '0x'+pages[lo].toString(16);
  const mid=(lo+hi)>>1;
  const indent=' '.repeat(depth);
  return 'if j < '+mid+' then\n'+indent+'  '+pageTree(lo,mid,depth+2)+
    '\n'+indent+'else\n'+indent+'  '+pageTree(mid,hi,depth+2);
}
const start=data.indexOf('private def primePage (j : ℕ) : ℕ :=\n');
const end=data.indexOf('\ndef primeCode (q : ℕ) : ℕ :=',start);
if (start<0 || end<0) throw new Error('Missing numerical certificate boundaries');
const rebuiltData=data.slice(0,start)+'private def primePage (j : ℕ) : ℕ :=\n  '+
  pageTree(0,pages.length,2)+'\n'+data.slice(end);

function blockSection(kind,predicate,width,last) {
  const count=Math.floor(last/width)+1;
  let result='';
  for (let j=0;j<count;j++)
    result+='private theorem '+kind+j+' : tableRange '+predicate+' '+(j*width)+' '+width+
      ' = true := by decide +kernel\n';
  result+='\nprivate theorem '+kind+'_blocks : ∀ j, j < '+count+' → tableRange '+predicate+
    ' (j*'+width+') '+width+' = true\n';
  for (let j=0;j<count;j++) result+='  | '+j+', _ => '+kind+j+'\n';
  result+='  | j+'+count+', h => by omega\n\n';
  result+='theorem '+kind+'_valid {i : ℕ} (hi : i ≤ '+last+') : '+predicate+' i = true := by\n';
  result+='  have h := '+kind+'_blocks (i/'+width+') (by omega)\n';
  result+='  have hm := tableRange_hit (j := i%'+width+') h (Nat.mod_lt _ (by decide))\n';
  result+='  have he : i/'+width+'*'+width+'+i%'+width+' = i := by omega\n';
  result+='  simpa only [he] using hm\n\n';
  return result;
}
const rebuiltBlocks='import W9061584.PrimeTableData\n\nnamespace W9061584.Search\n'+
  'set_option maxRecDepth 16384\n\n'+blockSection('prime','entryOK',16,900)+
  blockSection('cover','lookupOK',32,7001)+'end W9061584.Search\n';
if (action==='--write') {
  await writeFile(dataPath,rebuiltData);
  await writeFile(blocksPath,rebuiltBlocks);
} else if (data!==rebuiltData || blocks!==rebuiltBlocks) {
  throw new Error('Checked-in certificate material differs from regeneration');
}
console.log('901 prime rows, 7002 lookup certificates, 276 numerical blocks');
