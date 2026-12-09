import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function replayWithAlternativeWheel(source) {
  const requireFact = (value, reason) => { if (!value) throw Error(reason); };
  const maskLine = source.match(/^def masks : List[^\n]*?:= (.+)$/m)[1];
  const masks = new Map(Array.from(maskLine.matchAll(/\((\d+),(\d+)\)/g), m => [Number(m[1]), BigInt(m[2])]));
  const base = 278460n, limit=10n**17n, originalStride=8952879122460n;
  const rows = [1n];
  let stride=base, residues=rows;
  for (const q of [47, 19, 23, 29, 43]) {
    const prime=BigInt(q), allowed=masks.get(q);
    const next=[];
    for (const r of residues) {
      for (let n=r, t=0; t<q; t++,n+=stride) {
        if ((allowed>>(n%prime))&1n) next.push(n);
      }
    }
    residues=next;
    stride*=prime;
    masks.delete(q);
  }
  requireFact(stride!==originalStride,'wheel must differ');
  const width=limit/stride+1n, cap=(1n<<width)-1n;
  const phases=[];
  for (const [q,allowed] of masks) {
    const prime=BigInt(q), step=stride%prime;
    const repetitions=(width+prime-1n)/prime;
    const geometric=((1n<<(prime*repetitions))-1n)/((1n<<prime)-1n);
    const byResidue=[];
    for (let s=0;s<q;s++) {
      let pattern=0n;
      for(let t=0;t<q;t++){
        if((allowed>>((BigInt(s)+step*BigInt(t))%prime))&1n)pattern|=1n<<BigInt(t);
      }
      byResidue.push((pattern*geometric)&cap);
    }
    phases.push({q:prime,byResidue});
  }
  const perOriginalRow=new Map(), allIndices=[];
  let examined=0;
  for(const r of residues) {
    let bits=(1n<<((limit-r)/stride+1n))-1n;
    for(const phase of phases){
      bits&=phase.byResidue[Number(r%phase.q)];
      if(bits===0n)break;
    }
    const digits=bits.toString(16);
    for(const m of digits.matchAll(/[1-9a-f]/g)){
      const nib=parseInt(m[0],16),shift=(digits.length-1-m.index)*4;
      for(let bit=0;bit<4;bit++){
        if(!(nib&(1<<bit)))continue;
        const n=r+stride*BigInt(shift+bit);
        requireFact(n<=limit&&n%base===1n,'bad survivor');
        const r0=Number(n%originalStride), t=Number(n/originalStride);
        if(!perOriginalRow.has(r0))perOriginalRow.set(r0,[]);
        perOriginalRow.get(r0).push(t);allIndices.push(Number((n-1n)/base));examined++;
      }
    }
  }
  const ranks=Array.from(source.matchAll(/^  let rank(\d+) := [^\n]*?\*(\d+)\+\(\(\(0x([0-9a-f]+) : ℕ\)/gm),m=>({q:+m[1],count:+m[2],field:BigInt('0x'+m[3])}));
  requireFact(ranks.length===5,'could not parse all emitted rank fields');
  const block=source.split('private def ownerPages : Array (ℕ × ℕ) := #[')[1].split('\n]')[0];
  const pages=Array.from(block.matchAll(/\(0x([0-9a-f]+),0x([0-9a-f]+)\)/g),m=>[BigInt('0x'+m[1]),BigInt('0x'+m[2])]);
  const familyText=source.match(/private def families [^\n]*:=\s*\[([^\]]+)\]/)[1];
  const families=Array.from(familyText.matchAll(/\((\d+),(\d+),(\d+)\)/g),m=>m.slice(1).map(BigInt));
  let witnesses=0,units=0,largest=0;const used=new Set();
  for(const [r,positions] of perOriginalRow){
    let key=0;
    for(const rank of ranks){
      key=key*rank.count+Number((rank.field>>BigInt(6*(r%rank.q)))&63n);
    }
    requireFact(!used.has(key),'two occupied source rows share a key');used.add(key);
    const [offsets,words]=pages[Math.floor(key/256)];
    const start=(offsets>>BigInt(10*(key%256)))&1023n;
    let stream=words>>(10n*start);
    positions.sort((a,b)=>b-a);largest=Math.max(largest,positions.length);
    for(const t of positions){
      const n=BigInt(r)+originalStride*BigInt(t),id=Number(stream&1023n);
      stream>>=10n;
      if(n===1n){units++;continue}
      const [a,d,f]=families[id];
      const modulus=5n*a*d, target=5n*a*a*d+1n;
      requireFact((n+f)%modulus===0n&&target%f===0n,'invalid emitted family');
      const v=(n+f)/modulus,e=target/f,h=v*e-a;
      const x=a*v*d,y=h*v*d,z=a*h*d*n;
      requireFact(0n<x&&x<y&&y<z&&n<5n*x&&5n*x<=3n*n,'unordered denominators');
      requireFact(x%a===0n&&x%v===0n&&(v+n*a)%(5n*x-n)===0n,'weighted divisors');
      requireFact(5n*x*y*z===n*(x*y+x*z+y*z),'Egyptian identity');
      witnesses++;
    }
  }
  allIndices.sort((a,b)=>a-b);
  requireFact(allIndices.every((v,i)=>i===0||v>allIndices[i-1]),'duplicate input');
  requireFact(witnesses+units===examined,'wrong count');
  return {wheel_primes:[47,19,23,29,43],wheel_stride:stride.toString(),alternative_rows:residues.length,
    remaining_masks:phases.length,binary_width:width.toString(),emitted_owner_pages:pages.length,
    emitted_dictionary:families.length,occupied_original_rows:used.size,max_row_positions:largest,
    survivors:examined,unit:units,strict_ordered_weighted_certificates:witnesses,
    sorted_index_sha256:createHash('sha256').update(allIndices.join('\n')+'\n').digest('hex')};
}

const proof=readFileSync(process.argv[2],'utf8');
if(createHash('sha256').update(proof).digest('hex')!=='e188c9593305e1850817c245f462c3b5412418e3e29eff4afa3bf3a7c4f6f6a4')throw Error('source changed');
const receipt=replayWithAlternativeWheel(proof);
if(receipt.sorted_index_sha256!=='ab16bd55c0f7ffd1cc06eaf61ee43c1290c28ec524ddb924c4780ebf1b074b77')throw Error('different survivors');
console.log(JSON.stringify(receipt,null,2));
