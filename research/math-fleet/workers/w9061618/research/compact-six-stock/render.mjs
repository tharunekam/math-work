import fs from "node:fs";
import {createHash} from "node:crypto";
function asList(xs,perLine){const parts=[];for(let i=0;i<xs.length;i+=perLine)parts.push('  '+xs.slice(i,i+perLine).map(s=>'0x'+s).join(','));return '[\n'+parts.join(',\n')+']'}
function makeData(stages,pages){let defs=['import E19PhysicalPages','import E19PartialChild','','namespace E19CompactSix','open E19ProceduralCensus E19CensusAdvance E19CensusOrder E19PhysicalPages E19PaletteTransport'];for(const v of stages){defs.push('','set_option maxRecDepth 240000 in','def witnesses'+v.rank+' : List Nat := '+asList(v.words,8));}defs.push('','def hints : Nat → List Nat');for(const v of stages)defs.push('  | '+(v.rank-1)+' => witnesses'+v.rank);defs.push('  | _ => []','','def radix : Nat → Nat');for(const v of stages)defs.push('  | '+(v.rank-1)+' => '+(2**v.bit_width));defs.push('  | _ => 1','','set_option maxRecDepth 240000 in','def colors : List Nat := '+asList(pages,1),'',`def verified : Bool :=
  ((List.range 6).all fun j => (E19RowOrderHints.bank radix hints j).all E19CensusAdvance.regular) &&
    E19PhysicalPages.check colors (E19RowOrderHints.bank radix hints 6)

theorem ready (pass : verified = true) : E19PartialChild.RankComplete 6 := by
  intro rows geometry count
  obtain ⟨regularity,palettes⟩ := Bool.and_eq_true_iff.mp pass
  have good (j : Nat) (hj : j < 6) (p : Family) (hp : p ∈ E19RowOrderHints.bank radix hints j) :
      E19CensusAdvance.regular p = true :=
    List.all_eq_true.mp (List.all_eq_true.mp regularity j (List.mem_range.mpr hj)) p hp
  obtain ⟨ordered,perm,legal⟩ := E19CensusOrder.arrange geometry
  obtain ⟨model,member,iso⟩ := E19RowOrderHints.represented radix hints good ordered legal
    (perm.nodup geometry.distinct) (perm.length_eq.symm.trans count)
  obtain ⟨q,code,relation,last⟩ := E19PhysicalPages.all_sound palettes model member
  exact ⟨q,code,E19Unordered.trans (E19Unordered.trans (equivalent_of_perm perm) iso) relation,last⟩

end E19CompactSix
#print axioms E19CompactSix.ready`);
return defs.join('\n')+'\n'}

const [base,folder,output]=process.argv.slice(2);
const original=fs.readFileSync(base,"utf8");
const origDigest=createHash('sha256').update(original).digest('hex');
if(origDigest!=="35a541dec205c6fb00827448554009e227d09626be0694b5a3bee834a4a94d79") throw Error('wrong base child');
const packet=JSON.parse(fs.readFileSync(folder+'/certificate.json','utf8'));
const data=makeData(packet.row_orders,packet.colors);
if(data!==fs.readFileSync(folder+'/E19CompactSix.lean','utf8'))throw Error('archived data source');
const strip=q=>q.split('\n').filter(line=>!line.startsWith('import ')&&!line.startsWith('#print axioms')).join('\n').trim();
const prefix=original.slice(0,original.indexOf('namespace E19ProceduralOrder\n')).trimEnd();
const target=original.slice(original.lastIndexOf('set_option maxRecDepth')).replace('(E19NoCutsChild.complete (k := 6) (by decide +kernel))','(E19CompactSix.ready (by decide +kernel))');
const joined=[prefix,strip(fs.readFileSync(folder+'/E19RowOrderHints.lean','utf8')),strip(fs.readFileSync(folder+'/E19PhysicalPages.lean','utf8')),strip(data),target].join('\n\n');
if(Buffer.byteLength(joined)>512*1024)throw Error('stock size limit');
fs.writeFileSync(output,joined);
console.log(Buffer.byteLength(joined),createHash('sha256').update(joined).digest('hex'));
