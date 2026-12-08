import { readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';

function REPLAY(source,addRow) {
  function requireFact(value, message) {
    if (!value) throw new Error(message);
  }
  function definition(name) {
    const match = source.match(new RegExp("^def " + name + " [^\\n]*?:= (.+)$", "m"));
    requireFact(match, "Missing definition " + name);
    return match[1];
  }
  function pairs(name) {
    return Array.from(definition(name).matchAll(/\((\d+),(\d+)\)/g), m => [Number(m[1]), BigInt(m[2])]);
  }
  const head = pairs("headMasks"), tail = pairs("tailMasks");
  const stride = BigInt(definition("stride")), bound = BigInt(definition("bound"));
  const width = BigInt(definition("width")), prefixMod = Number(definition("prefixMod"));
  const widthMask = (1n << width) - 1n;
  const pats = new Map();
  const pattern = /^def pat(\d+) : BasisPattern := ⟨(\d+),(\d+),(\d+),(0x[0-9a-f]+)⟩$/gm;
  let testedBasisBits = 0;
  for (const match of source.matchAll(pattern)) {
    const [, name, modulus, maskText, invText, baseText] = match;
    const q = Number(modulus), mask = BigInt(maskText), inv = Number(invText), basis = BigInt(baseText);
    requireFact(Number(name) === q && q > 0 && BigInt(q) <= width, "Bad pattern modulus");
    requireFact(stride * BigInt(inv) % BigInt(q) === 1n, "Bad modular inverse");
    requireFact(basis >> BigInt(q) === (basis & widthMask), "Bad high-period identity");
    for (let i = 0; i < q; ++i) {
      const left = (basis >> BigInt(i)) & 1n;
      const right = (mask >> (stride * BigInt(i) % BigInt(q))) & 1n;
      requireFact(left === right, "Incorrect basis bit");
      testedBasisBits++;
    }
    pats.set(q, {q, inv, mask, basis});
  }
  const table = Array.from(definition("tables").matchAll(/pat(\d+)/g), m => pats.get(Number(m[1])));
  requireFact(table.length === tail.length && table.every((t, i) => t.q === tail[i][0] && t.mask === tail[i][1]), "Embedded table order");
  const familyText = source.match(/private def families [^\n]*:=\s*\[([^\]]+)\]/)[1];
  const families = Array.from(familyText.matchAll(/\((\d+),(\d+),(\d+)\)/g), m => {
    const [a, d, f] = m.slice(1).map(BigInt);
    requireFact(a > 0n && d > 0n && f > 0n && (5n*a*a*d + 1n) % f === 0n, "Invalid family");
    return {mod: 5n*a*d, f};
  });
  const parts = Array.from(source.matchAll(/^private def residuesPart(\d+) : List ℕ := \[([^\]]+)\]$/gm), m => ({id:Number(m[1]),rows:m[2].split(/\s*,\s*/).map(Number)}));
  let prefix = [1], mod = 278460;
  function extend(old, M, [q, mask]) {
    return old.flatMap(r => {
      const found=[];
      for (let t = 0; t < q; ++t) {
        const newR = r + M*t;
        if ((mask >> BigInt(newR % q)) & 1n) found.push(newR);
      }
      return found;
    });
  }
  for (const test of head.slice(0, 3)) {
    prefix = extend(prefix, mod, test);
    mod *= test[0];
  }
  const listed = parts.flatMap(p => p.rows);
  requireFact(mod === prefixMod && prefix.length === listed.length && prefix.sort((a,b)=>a-b).every((r,i)=>r===listed[i]), "Incorrect partition of first three masks");
  const fuel = Number(source.match(/^def positions [^\n]*:= collectPositions (\d+) /m)[1]);
  for(const p of table) p.shifts=Array.from({length:p.q},(_,j)=>(p.basis>>BigInt(j))&widthMask);
  const ks=[], chunks=[];
  for (const {id,rows} of parts) {
    let rr = rows, M = mod;
    for (const test of head.slice(3)) {
      rr = extend(rr, M, test);
      M *= test[0];
    }
    requireFact(BigInt(M) === stride && parts[chunks.length].id === id, "Wrong stride or chunk identity");
    const chunk = {id,leaves:rr.length,occupiedLeaves:0,positions:0,maximumPositionsPerLeaf:0,familyTests:0};
    for (const r of rr) {
      const rN = BigInt(r);
      let bitmap = (1n << ((bound-rN)/stride+1n))-1n;
      for (const pat of table) {
        const h = (r%pat.q)*pat.inv%pat.q;
        bitmap &= pat.shifts[h];
        if (bitmap===0n) break;
      }
      const original = bitmap;
      let count = 0, reconstructed = 0n;
      const hex=bitmap.toString(16);
      const set=[];
      for(const char of hex.matchAll(/[1-9a-f]/g)) {
        const nibble=parseInt(char[0],16), shift=4*(hex.length-1-char.index);
        for(let i=3;i>=0;i--)if((nibble>>i)&1)set.push(shift+i);
      }
      const ids=[];
      for(const index of set) {
        if(count>=fuel)throw Error('Insufficient set-bit fuel');
        const t = BigInt(index);
        const bit = 1n << t;
        reconstructed |= bit;
        bitmap ^= bit;
        const n = rN + stride*t;
        requireFact(n<=bound && n%278460n===1n, "Position outside the interval");
        if (n!==1n) {
          let found = false;
          let familyIndex=0;
          for (const rule of families) {
            chunk.familyTests++;
            if ((n+rule.f) % rule.mod === 0n) {ids.push(familyIndex);found = true; break;}
            familyIndex++;
          }
          requireFact(found, "No family at "+n);
        } else { ids.push(0); }
        ks.push(Number((n-1n)/278460n));
        count++;
      }
      requireFact(original===reconstructed && bitmap===0n, "Fuel-exhausted bitmap");
      addRow(r,ids);
      chunk.positions += count;
      if (count) chunk.occupiedLeaves++;
      chunk.maximumPositionsPerLeaf = Math.max(chunk.maximumPositionsPerLeaf,count);
    }
    chunks.push(chunk);
  }
  ks.sort((a,b)=>a-b);
  requireFact(ks.every((k,i)=>i===0||k>ks[i-1]), "Duplicate output index");
  const sum=field=>chunks.reduce((a,c)=>a+c[field],0);
  return {tables:table.length, testedBasisBits,families:families.length, width:Number(width),stride:String(stride),prefixes:listed.length,chunks:chunks.length,leaves:sum("leaves"),occupiedLeaves:sum("occupiedLeaves"),positions:sum("positions"),familyTests:sum("familyTests"),maximumPositionsPerLeaf:Math.max(...chunks.map(c=>c.maximumPositionsPerLeaf)),fuel,maximumChunkPositions:Math.max(...chunks.map(c=>c.positions)),maximumChunkFamilyTests:Math.max(...chunks.map(c=>c.familyTests)),perChunk:chunks,shardHashes:Array.from({length:10},(_,j)=>{
    const lower=BigInt(j)*10n**17n,upper=lower+10n**17n;
    const indices=ks.filter(k=>{const p=278460n*BigInt(k)+1n;return lower<p&&p<=upper});
    return createHash("sha256").update(indices.join("\n")+"\n").digest("hex");
  })};
}



function assignOwners(source) {
  const familiesText = source.match(/private def families [^\n]*:=\s*\[([^\]]+)\]/)[1];
  const bank = Array.from(familiesText.matchAll(/\((\d+),(\d+),(\d+)\)/g), m => m.slice(1).map(BigInt));
  const headText=source.match(/^def headMasks [^\n]*?:= (.+)$/m)[1];
  const gates=Array.from(headText.matchAll(/\((\d+),(\d+)\)/g),m=>[Number(m[1]),BigInt(m[2])]);
  const ranks=gates.map(([q,mask])=>{
    const indices=Array(q).fill(-1);let count=0,packed=0n;
    for(let i=0;i<q;i++){if((mask>>BigInt(i))&1n){indices[i]=count;packed|=BigInt(count)<<(6n*BigInt(i));count++}}
    return {q,indices,count,packed:packed.toString(16)};
  });
  const rowCount=ranks.reduce((x,r)=>x*r.count,1);
  const owners=Array(rowCount);
  function rowKey(r){let key=0;for(const rank of ranks){const i=rank.indices[r%rank.q];if(i<0)throw Error("row fails a head mask");key=key*rank.count+i;}return key;}
  function addRow(r,ids){const key=rowKey(r);if(owners[key]!==undefined)throw Error("row collision");owners[key]=ids;}
  const census=REPLAY(source,addRow);
  if(owners.filter(Array.isArray).length!==rowCount)throw Error('incomplete key space');
  const pages=[];let ownerCount=0,maxSlots=0,maxWidth=0;const pageSize=256;
  for(let start=0;start<rowCount;start+=pageSize){
    let prefix=0n, data=0n,slot=0;
    for(let r=start;r<Math.min(start+pageSize,rowCount);r++){
      if(slot>=1024)throw Error('ten-bit page offset exceeded');
      prefix|=BigInt(slot)<<(10n*BigInt(r-start));
      for(const owner of owners[r]){
        if(owner<0||owner>=bank.length)throw Error('family tag out of range');
        data|=BigInt(owner)<<(10n*BigInt(slot));slot++;
      }
      maxWidth=Math.max(maxWidth,owners[r].length);
    }
    pages.push([prefix.toString(16),data.toString(16)]);ownerCount+=slot;maxSlots=Math.max(maxSlots,slot);
  }
  let decoded=0;
  for(let i=0;i<rowCount;i++){
    const [offsets,stream]=pages[Math.floor(i/pageSize)];
    const offset=Number((BigInt('0x'+offsets)>>(10n*BigInt(i%pageSize)))&1023n);
    let value=BigInt('0x'+stream)>>(10n*BigInt(offset));
    for(const expected of owners[i]){if(Number(value&1023n)!==expected)throw Error('owner decode mismatch');value>>=10n;decoded++;}
  }
  if(decoded!==ownerCount||ownerCount!==census.positions)throw Error('decoded total');
  return {ranks,pages,census,receipt:{rows:rowCount,families:bank.length,page_size:pageSize,pages:pages.length,tags:ownerCount,positive_certificates:ownerCount-1,largest_page_slots:maxSlots,largest_row:maxWidth,tag_field_bits:10,raw_tag_bits:10*ownerCount,decoded_and_matched:decoded}};
}

function emitOwnerProof(base, assigned, decoder, bankProof) {
  if(!base.includes('def seekTop (bits : Nat)'))throw Error('expected pinned search source');
  const coreStart=decoder.indexOf('namespace Sierpinski.OwnerStream');
  const coreEnd=decoder.indexOf('/-- The check supplies');
  const core=decoder.slice(coreStart,coreEnd)+'end Sierpinski.OwnerStream\n\n';
  let out=base.replace('namespace SierpinskiBitmapRange17',core+'namespace SierpinskiBitmapRange17');
  out=out.replace('def masks : List',bankProof+'\ndef masks : List');
  let keyLines='',key='0';
  for(const row of assigned.ranks){
    const entry='((0x'+row.packed+' : ℕ) >>> (6*(r%'+row.q+'))) % 64';
    const next='rank'+row.q;
    keyLines+='  let '+next+' := '+key+'*'+row.count+'+('+entry+')\n';
    key=next;
  }
  const pages='private def ownerPages : Array (ℕ × ℕ) := #[\n'+assigned.pages.map(p=>'  (0x'+p[0]+',0x'+p[1]+')').join(',\n')+'\n]\n';
  const lookup=pages+'\nprivate def ownerStream (r : ℕ) : ℕ :=\n'+keyLines+'  let page := ownerPages['+key+'/256]?.getD (0,0)\n  let start := (page.1 >>> (10*('+key+'%256))) % 1024\n  page.2 >>> (10*start)\n\n';
  const verify='def verified (r : ℕ) : Bool :=\n  Sierpinski.OwnerStream.check (fun bits => seekTop bits 14 0)\n    (fun j id => SierpinskiFiniteRange17.ownerHit (r+stride*j) id)\n    '+assigned.receipt.largest_row+' (bitmap r) (ownerStream r)\n\n';
  const start=out.indexOf('private def collectPositions');
  const end=out.indexOf('def headMasks',start);
  if(start<0||end<0)throw Error('missing verified interval');
  out=out.slice(0,start)+lookup+verify+out.slice(end);
  const a=out.indexOf('  have hv : bitmap r = bitMask (positions r)');
  const b=out.indexOf('lemma scan_sound',a);
  if(a<0||b<0)throw Error('missing verified_sound tail');
  const proof='  unfold verified at hc\n  obtain ⟨id,opt⟩ := Sierpinski.OwnerStream.covers hc hb\n  have goodAt : SierpinskiFiniteRange17.good (r+stride*t) = true :=\n    SierpinskiFiniteRange17.ownerHit_sound opt\n  simpa only [←heq] using goodAt\n\n';
  return out.slice(0,a)+proof+out.slice(b);
}

const [basePath,decoderPath,bankPath,outputPath,receiptPath]=process.argv.slice(2);
if(!receiptPath)throw Error('Use base.lean Decoder.lean Bank.lean output.lean receipt.json');
const input=readFileSync(basePath,'utf8');
const sha=text=>createHash('sha256').update(text).digest('hex');
if(sha(input)!=='f6319df2a121c641888747ea93228ea17670e30645de47edb8e742f9ba08fbe7')throw Error('unexpected base source');
const assigned=assignOwners(input);
const output=emitOwnerProof(input,assigned,readFileSync(decoderPath,'utf8'),readFileSync(bankPath,'utf8'));
if(sha(output)!=='e188c9593305e1850817c245f462c3b5412418e3e29eff4afa3bf3a7c4f6f6a4')throw Error('source digest mismatch');
writeFileSync(outputPath,output);
writeFileSync(receiptPath,JSON.stringify({...assigned.receipt,source_sha256:sha(output),sha256_sorted_indices:assigned.census.shardHashes[0]},null,2)+'\n');
