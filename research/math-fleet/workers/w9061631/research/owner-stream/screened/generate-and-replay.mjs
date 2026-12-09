import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function replayWithAlternativeWheel(source,onWitness) {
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
      if(n===1n){if(onWitness)onWitness(n,id);units++;continue}
      const [a,d,f]=families[id];
      const modulus=5n*a*d, target=5n*a*a*d+1n;
      requireFact((n+f)%modulus===0n&&target%f===0n,'invalid emitted family');
      const v=(n+f)/modulus,e=target/f,h=v*e-a;
      const x=a*v*d,y=h*v*d,z=a*h*d*n;
      requireFact(0n<x&&x<y&&y<z&&n<5n*x&&5n*x<=3n*n,'unordered denominators');
      requireFact(x%a===0n&&x%v===0n&&(v+n*a)%(5n*x-n)===0n,'weighted divisors');
      requireFact(5n*x*y*z===n*(x*y+x*z+y*z),'Egyptian identity');
      if(onWitness)onWitness(n,id);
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
function residualWitnesses(source, rows, replay){
  const masks=rows.map(row=>({period:BigInt(row.period),mask:BigInt(row.mask)}));
  const tags=[];
  const census=replay(source,(n,id)=>{
    if(n===1n)return;
    const k=(n-1n)/278460n;
    if(masks.every(gate=>((gate.mask>>(k%gate.period))&1n)===1n))tags.push([k,id]);
  });
  tags.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);
  if(tags.length!==11690)throw Error('unexpected residual count: '+tags.length);
  return {tags,original:census.strict_ordered_weighted_certificates};
}
function fitHash(tags){
  for(const tableSize of [12289,12553,12799,13103,14009,16381]) {
    for(const buckets of [4093,4001,4153,4201,5003]) {
      const groups=Array.from({length:buckets},()=>[]);
      for(const [k,id] of tags)groups[Number(k%BigInt(buckets))].push([Number(k%BigInt(tableSize)),id]);
      const ordered=groups.map((arr,i)=>[arr,i]).sort((a,b)=>b[0].length-a[0].length||a[1]-b[1]);
      const ids=new Int32Array(tableSize);ids.fill(-1);
      const shifts=Array(buckets).fill(0);
      let success=true;
      for(const [records,bucket] of ordered){
        if(!records.length)break;
        const local=new Map();for(const [key,tag] of records)local.set(key,tag);
        if(records.some(([key,tag])=>local.get(key)!==tag)){success=false;break;}
        let delta=0;
        for(;delta<tableSize;delta++){
          if(records.every(([key,tag])=>{const v=ids[(key+delta)%tableSize];return v===-1||v===tag}))break;
        }
        if(delta===tableSize){success=false;break;}
        shifts[bucket]=delta;
        for(const [key,tag] of records)ids[(key+delta)%tableSize]=tag;
      }
      if(!success)continue;
      const integers=Array.from(ids, x=>x<0?0:x);
      for(const [k,tag] of tags){
        const index=(Number(k%BigInt(tableSize))+shifts[Number(k%BigInt(buckets))])%tableSize;
        if(integers[index]!==tag)throw Error('wrong decoded tag');
      }
      return {buckets,tableSize,maxDisplacement:Math.max(...shifts),shiftBits:Math.max(1,Math.max(...shifts).toString(2).length),
        occupiedSlots:ids.filter(x=>x>=0).length,occupiedBuckets:groups.filter(g=>g.length).length,
        maximumBucket:ordered[0][0].length,shifts,integers};
    }
  }
  throw Error('no valid table shape');
}
function prefixedFinite(source,prefilter,rows) {
  if(rows.length!==3)throw Error('Expected three complete masks');
  const width=BigInt(source.match(/def width : ℕ := (\d+)/)[1]),step=32151401n;
  const suffix=source.includes('SierpinskiFiniteRange19')?'19':source.includes('SierpinskiFiniteRange18')?'18':'17';
  const F='SierpinskiFiniteRange'+suffix, B='SierpinskiBitmapRange'+suffix;
  if(!source.includes('namespace '+F)||!source.includes('lemma verified_sound'))throw Error('Unrecognized finite proof');
  function inv(a,m){let r=m,R=a,x=0n,X=1n;while(R){const n=r/R;[r,R]=[R,r%R];[x,X]=[X,x-n*X]}if(r!==1n)throw Error('Nonunit');return (x%m+m)%m}
  const extra='SierpinskiOriginalResidueFamilies', core=prefilter.slice(prefilter.indexOf('namespace '+extra));
  let s=source.replace('namespace '+B,core+'\nnamespace '+B);
  const intro='\nnamespace '+F+'\n\n';
  const binding=[
    ...rows.map(row=>'private theorem sub'+row.period+' : '+extra+'.families'+row.period+'.all (fun t => decide (t ∈ families)) = true := by\n  set_option maxRecDepth 20000 in decide +kernel\n'),
    'private theorem true_of_mask_zero {k Q M : ℕ} {ts : List '+extra+'.Family} (hq : 0<Q)',
    '    (valid : '+extra+'.valid Q M ts = true)',
    '    (subset : ts.all (fun t => decide (t ∈ families)) = true) (zero : M.testBit (k%Q) = false) :',
    '    good (278460*k+1) = true := by',
    '  obtain ⟨t,hm,_,_,_,_,hf⟩ := '+extra+'.lift hq valid zero',
    '  have full : t ∈ families := of_decide_eq_true (List.all_eq_true.mp subset t hm)',
    '  change (decide (278460*k+1 = 1) || families.any (fits (278460*k+1))) = true',
    '  apply Bool.or_eq_true_iff.mpr',
    '  apply Or.inr',
    '  exact List.any_eq_true.mpr ⟨t,full,decide_eq_true_eq.mpr hf⟩',
    '',
    'theorem alive_of_failure (k : ℕ) (bad : good (278460*k+1) ≠ true) : '+extra+'.survives k = true := by',
    '  have yes {b : Bool} (h : b ≠ false) : b = true := by cases b <;> simp_all',
    ...rows.map((r,i)=>'  have h'+i+' : '+extra+'.mask'+r.period+'.testBit (k%'+r.period+') = true :=\n    yes (fun z => bad (true_of_mask_zero (by decide : 0<'+r.period+') '+extra+'.checked'+r.period+' sub'+r.period+' z))'),
    '  simp ['+extra+'.survives,h0,h1,h2]',
    ''
  ].join('\n');
  const end=s.indexOf('end '+F);if(end<0)throw Error('Scope');s=s.slice(0,end)+binding+s.slice(end);
  const generated=[];
  for(const row of rows){
    const q=BigInt(row.period),mask=BigInt(row.mask),inverse=inv(step%q,q),n=width+q,copies=(n+q-1n)/q;
    let seed=0n;for(let i=0n;i<q;i++)seed|=((mask>>(step*i%q))&1n)<<i;
    generated.push('private def screen'+q+' : BasisPattern := ⟨'+q+','+extra+'.mask'+q+','+inverse+',\n  ('+seed+' * ((2^'+q*copies+'-1) / (2^'+q+'-1))) % 2^'+n+'⟩',
    'set_option maxRecDepth 25000 in\nset_option maxHeartbeats 50000000 in\nprivate theorem screenValid'+q+' : basisValid 32151401 width screen'+q+' = true := by decide +kernel');
  }
  generated.push('private def screens : List BasisPattern := ['+rows.map(r=>'screen'+r.period).join(',')+']',
    'private def screenPairs : List (ℕ × ℕ) := ['+rows.map(r=>'('+r.period+','+extra+'.mask'+r.period+')').join(',')+']',
    'private theorem screens_pairs : screens.map (fun e => (e.q,e.mask)) = screenPairs := by rfl',
    'private theorem screens_valid : screens.all (basisValid 32151401 width) = true := by\n  simp only [screens,List.all_cons,List.all_nil,'+rows.map(r=>'screenValid'+r.period).join(',')+',Bool.true_and]',
    'private def screenRows (r : ℕ) : List ℕ :=\n  if r%278460=1 then screens.map (fun e => basisRow 32151401 width e (r/278460)) else []');
  s=s.replace('def bitmap (r : ℕ) : ℕ :=\n  intersection (tables.map (fun e => basisRow stride width e r))',generated.join('\n\n')+'\n\ndef bitmap (r : ℕ) : ℕ :=\n  intersection ((tables.map (fun e => basisRow stride width e r)) ++ screenRows r)');
  const pos=s.indexOf('  let t := n/stride',s.indexOf('lemma verified_sound'));s=s.slice(0,pos)+'  by_cases hg : '+F+'.good n = true\n  · exact hg\n'+s.slice(pos);
  const start=s.indexOf('    · intro B hB',pos),endHb=s.indexOf('      exact List.all_eq_true.mp hp (e.q,e.mask) hmem',start);
  if(start<0||endHb<0)throw Error('Missing membership proof');
  const endLine=s.indexOf('\n',endHb),original=s.slice(start,endLine).split('\n').slice(1).map(line=>'  '+line).join('\n');
  const screenProof=[
    '    · intro B hB',
    '      rcases List.mem_append.mp hB with hB | hB',
    '      · '+original.trimStart(),
    '      · by_cases cls : r%278460=1',
    '        · simp only [screenRows,if_pos cls] at hB',
    '          obtain ⟨e,he,rfl⟩ := List.mem_map.mp hB',
    '          rw [basisRow_sound (List.all_eq_true.mp screens_valid e he) ht]',
    '          have repr : n = 278460*(r/278460 + 32151401*t) + 1 := by',
    '            have decomp := Nat.mod_add_div r 278460',
    '            change n = r+8952879122460*t at heq',
    '            omega',
    '          have bad : '+F+'.good (278460*(r/278460+32151401*t)+1) ≠ true := by simpa only [← repr] using hg',
    '          have certified := '+F+'.alive_of_failure (r/278460+32151401*t) bad',
    '          have possible : '+F+'.passes screenPairs (r/278460+32151401*t) = true := by',
    '            simpa only ['+F+'.passes,screenPairs,'+extra+'.survives,List.all_cons,List.all_nil,Bool.and_true] using certified',
    '          have member : (e.q,e.mask) ∈ screenPairs := by',
    '            rw [← screens_pairs]',
    '            exact List.mem_map.mpr ⟨e,he,rfl⟩',
    '          exact List.all_eq_true.mp possible (e.q,e.mask) member',
    '        · simp [screenRows,cls] at hB'].join('\n');
  s=s.slice(0,start)+screenProof+s.slice(endLine);
  return s;
}

function emitResidualProof(base,core,rows,bankProof,perfect) {
  let s=prefixedFinite(base,core,rows);
  s=s.replace('def masks : List',bankProof+'\ndef masks : List');
  function fields(values,name,width){
    const pages=[];
    for(let i=0;i<values.length;i+=128){
      let word=0n;
      values.slice(i,i+128).forEach((value,j)=>{word|=BigInt(value)<<BigInt(j*width)});
      pages.push('0x'+word.toString(16));
    }
    return 'private def '+name+' : Array ℕ := #[\n  '+pages.join(',\n  ')+'\n]\n\n';
  }
  const hashes=fields(perfect.shifts,'displacements',perfect.shiftBits)+fields(perfect.integers,'tags',10)+
    'private def field (pages : Array ℕ) (bits i : ℕ) : ℕ :=\n'+
    '  let page := pages[i/128]?.getD 0\n  (page >>> (bits*(i%128))) % (1 <<< bits)\n\n'+
    'private def assigned (n : ℕ) : ℕ :=\n  let k := n/278460\n'+
    '  let delta := field displacements '+perfect.shiftBits+' (k%'+perfect.buckets+')\n'+
    '  field tags 10 ((k%'+perfect.tableSize+'+delta)%'+perfect.tableSize+')\n\n';
  const pos=s.indexOf('def verified (r : ℕ)');
  s=s.slice(0,pos)+hashes+s.slice(pos);
  const old='(positions r).all (fun t => SierpinskiFiniteRange17.good (r+stride*t))';
  const tagged='(positions r).all (fun t =>\n      SierpinskiFiniteRange17.ownerHit (r+stride*t) (assigned (r+stride*t)))';
  if(s.split(old).length!==3)throw Error('unexpected number of verified loop sites');
  s=s.replaceAll(old,tagged);
  s=s.replace('  simpa only [← heq] using hg\n\nlemma scan_sound','  simpa only [← heq] using SierpinskiFiniteRange17.ownerHit_sound hg\n\nlemma scan_sound');
  if(!s.includes('using SierpinskiFiniteRange17.ownerHit_sound hg'))throw Error('unmodified conclusion');
  s=s.replace('def positions (r : ℕ) : List ℕ := collectPositions 32', 'def positions (r : ℕ) : List ℕ := collectPositions 4');
  const fast='private def basisRowFast (W : ℕ) (e : BasisPattern) (r : ℕ) : ℕ :=\n'+
    '  (e.basis >>> ((e.inv*r)%e.q)) &&& ((1 <<< W)-1)\n\n'+
    'private theorem basisRowFast_eq (M W : ℕ) (e : BasisPattern) (r : ℕ) :\n'+
    '    basisRowFast W e r = basisRow M W e r := by\n'+
    '  simp only [basisRowFast,basisRow,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,\n'+
    '    Nat.shiftRight_eq_div_pow]\n\n';
  s=s.replace('private def screenRows (r : ℕ)',fast+'private def screenRows (r : ℕ)');
  s=s.replace('screens.map (fun e => basisRow 32151401 width e (r/278460))','screens.map (fun e => basisRowFast width e (r/278460))');
  s=s.replace('tables.map (fun e => basisRow stride width e r)','tables.map (fun e => basisRowFast width e r)');
  s=s.replace('    (2^((bound-r)/stride+1)-1)','    ((1 <<< ((bound-r)/stride+1))-1)');
  s=s.replace('simp only [Nat.testBit_two_pow_sub_one, hcap, decide_true]','simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one, hcap, decide_true]');
  s=s.replace('rw [row_sound he ht, ← heq]','rw [basisRowFast_eq stride width e r,row_sound he ht, ← heq]');
  s=s.replace('rw [basisRow_sound (List.all_eq_true.mp screens_valid e he) ht]','rw [basisRowFast_eq 32151401 width e (r/278460),basisRow_sound (List.all_eq_true.mp screens_valid e he) ht]');
  return s;
}
function validateResidual(source,reference,replay) {
  const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  const oldFamilies=source.match(/private def families [^\n]*:=\s*\[([^\]]+)\]/)[1];
  const tuples=t=>Array.from(t.matchAll(/\((\d+),(\d+),(\d+)\)/g),m=>m.slice(1).map(BigInt));
  const families=tuples(oldFamilies);
  const set=new Set(families.map(t=>t.join(',')));
  const masks=[],familiesByPeriod=[];
  for(const match of source.matchAll(/^def mask(\d+) : Nat := (0x[0-9a-f]+)$/gm)){
    const period=Number(match[1]),mask=BigInt(match[2]);
    const familyLine=source.match(new RegExp('^def families'+period+' : List Family := (.+)$','m'))[1];
    const options=tuples(familyLine);assert(options.every(t=>set.has(t.join(','))),'foreign family');
    const verified=[];
    for(let i=0;i<period;i++){
      if((mask>>BigInt(i))&1n){verified.push(null);continue;}
      const witness=options.find(([a,d,f])=>278460n*BigInt(period)%(5n*a*d)===0n&&(278460n*BigInt(i)+1n+f)%(5n*a*d)===0n);
      assert(witness,'bad periodic witness');verified.push(witness);
    }
    masks.push({period,mask,verified});familiesByPeriod.push(options.length);
  }
  assert(masks.length===3,'screen count');
  let basisChecks=0;
  for(const m of source.matchAll(/private def screen(\d+) : BasisPattern := ⟨(\d+),SierpinskiOriginalResidueFamilies\.mask\d+,(\d+),\s*\((\d+) \* \(\(2\^(\d+)-1\) \/ \(2\^(\d+)-1\)\)\) % 2\^(\d+)⟩/g)){
    const [q,mod,inv,seed,N,D,W]=m.slice(1).map(BigInt);
    const mask=masks.find(g=>g.period===Number(q)).mask;
    assert(q===mod&&D===q&&W===11264n+q&&32151401n*inv%q===1n,'wrong screen');
    const basis=seed*((1n<<N)-1n)/((1n<<D)-1n)% (1n<<W);
    assert((basis>>q)===(basis% (1n<<11264n)),'wrong period');
    for(let i=0n;i<q;i++)assert(((basis>>i)&1n)===((mask>>(32151401n*i%q))&1n),'wrong screen bit');
    basisChecks+=Number(q);
  }
  assert(basisChecks===9661,'missing pattern');
  function readPages(name){const p=source.split('private def '+name+' : Array ℕ := #[')[1].split('\n]')[0];return Array.from(p.matchAll(/0x[0-9a-f]+/g),m=>BigInt(m[0]));}
  const offsets=readPages('displacements'),values=readPages('tags');
  const field=(p,width,i)=>(p[Number(i/128n)]>>(width*(i%128n)))&((1n<<width)-1n);
  const match=source.match(/let delta := field displacements (\d+) \(k%(\d+)\)\s*field tags (\d+) \(\(k%(\d+)\+delta\)%(\d+)\)/);
  const [shiftWidth,buckets,tagWidth,mod,repeat]=match.slice(1).map(BigInt);
  assert(mod===repeat,'unequal hash moduli');
  const counts=[0,0,0,0],residualRows=new Map();let seen=0,unit=0;
  const c=replay(reference,(n)=>{
    const k=(n-1n)/278460n;let tuple,which=0;
    for(const gate of masks){
      tuple=gate.verified[Number(k%BigInt(gate.period))];
      if(tuple)break;which++;
    }
    counts[which]++;
    if(which===masks.length){const key=String(n%8952879122460n);residualRows.set(key,(residualRows.get(key)||0)+1);}
    if(n===1n){unit++;return;}
    if(!tuple){const delta=field(offsets,shiftWidth,k%buckets);tuple=families[Number(field(values,tagWidth,(k%mod+delta)%mod))];}
    const [a,d,f]=tuple,denom=5n*a*d;assert((n+f)%denom===0n&&(5n*a*a*d+1n)%f===0n,'bad family');
    const v=(n+f)/denom,e=(5n*a*a*d+1n)/f,h=v*e-a,x=a*v*d,y=h*v*d,z=a*h*d*n;
    assert(0n<x&&x<y&&y<z&&n<5n*x&&5n*x<=3n*n&&x%a===0n&&x%v===0n&&(v+n*a)%(5n*x-n)===0n,'ordered divisors');
    assert(5n*x*y*z===n*(x*y+x*z+y*z),'fraction');
    seen++;
  });
  const max=Math.max(...residualRows.values());
  assert(seen===136896&&unit===1&&max===4,'coverage');
  return {positive:seen,unit,buckets:counts,screen_period_bits:basisChecks,screen_family_counts:familiesByPeriod,
    residual_occupied_original_rows:residualRows.size,maximum_residual_row:max,all_input_digest:c.sorted_index_sha256};
}

const [basePath,referencePath,corePath,maskPath,bankPath,outputPath,receiptPath]=process.argv.slice(2);
if(!receiptPath)throw Error('Use minimal.lean owner-proof.lean CoreFamilies17.lean original-859-residues.json bank-fragment.txt out.lean receipt.json');
const read=p=>readFileSync(p,'utf8');
const sha=s=>createHash('sha256').update(s).digest('hex');
const reference=read(referencePath),base=read(basePath),core=read(corePath),rows=JSON.parse(read(maskPath));
if(sha(reference)!=='e188c9593305e1850817c245f462c3b5412418e3e29eff4afa3bf3a7c4f6f6a4'||sha(base)!=='f6319df2a121c641888747ea93228ea17670e30645de47edb8e742f9ba08fbe7')throw Error('wrong original');
const data=residualWitnesses(reference,rows,replayWithAlternativeWheel),hash=fitHash(data.tags);
const output=emitResidualProof(base,core,rows,read(bankPath),hash);
if(sha(output)!=='6b09706ed819837c2871c68fbf2ea88a6781d3a9628553d71b30011a678ff32c')throw Error('unexpected emitted source');
const receipt=validateResidual(output,reference,replayWithAlternativeWheel);
writeFileSync(outputPath,output);writeFileSync(receiptPath,JSON.stringify(receipt,null,2)+'\n');
