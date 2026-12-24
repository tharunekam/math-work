import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function prefixedFinite(source,prefilter,rows) {
  if(rows.length!==3)throw Error('Expected three complete masks');
  const width=BigInt(source.match(/def width : ℕ := (\d+)/)[1]),step=32151401n;
  const suffix=source.includes('SierpinskiFiniteRange19')?'19':source.includes('SierpinskiFiniteRange18')?'18':'17';
  const F='SierpinskiFiniteRange'+suffix, B='SierpinskiBitmapRange'+suffix;
  if(!source.includes('namespace '+F)||!source.includes('lemma verified_sound'))throw Error('Unrecognized finite proof');
  function inv(a,m){let r=m,R=a,x=0n,X=1n;while(R){const n=r/R;[r,R]=[R,r%R];[x,X]=[X,x-n*X]}if(r!==1n)throw Error('Nonunit');return (x%m+m)%m}
  const extra='SierpinskiResidueFamilies', core=prefilter.slice(prefilter.indexOf('namespace '+extra));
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
const [input,screen,masks,output]=process.argv.slice(2);
const sha=s=>createHash('sha256').update(s).digest('hex');
const source=readFileSync(input,'utf8'), filter=readFileSync(screen,'utf8'), rows=JSON.parse(readFileSync(masks,'utf8'));
if(sha(source)!=='de2ebcce466c0d3067b20874935cb575e9f3cc555ce3058ccfc798cfdfc45813')throw Error('Unexpected full 10^19 source');
const result=prefixedFinite(source,filter,rows);if(sha(result)!=='0985749624eb237b494c0af611470aa89ddafdb5941e7bd1871c41c1f7409dd4')throw Error('Changed prefiltered candidate');
writeFileSync(output,result);
