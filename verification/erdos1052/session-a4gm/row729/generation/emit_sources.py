from pathlib import Path
import hashlib,json,re,sys
root=Path(sys.argv[1]).resolve();gen=root/'generation-attempt1'
m=json.loads((gen/'checkpoints.json').read_text());pre=json.loads((root/'verification/erdos1052/session-a4gm/row729/generation/source-preflight.json').read_text())
row=729;base=7537;cut=49;encoded=900;total=905;count=34
assert m['packet_index']==row and m['original_table_index']==165 and m['base']==base and m['cut_exponent']==cut
assert int(m['cell_decimal'])==int(pre['cell'],16) and m['initial_packed_instructions']==encoded
cs=m['checkpoints'];assert len(cs)==count+1 and m['segments']==count and m['total_fuel_budget']==total
assert [p['fuel_from_previous'] for p in cs]==[0, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 4, 1, 1, 1, 1, 1]
assert cs[29]['word_decimal']=='0' and cs[29]['pending_count']==5
assert cs[-1]['word_decimal']=='0' and cs[-1]['pending_count']==0
raw=(gen/'Checkpoints.lean').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='d962cd55be7170da7cfc101e832954f106347103f9c16980d89b897f91bfc0e1'
assert re.findall(r'^def (c\d+) :',raw.decode(),re.M)==[c['name'] for c in cs]
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',raw.decode())
dest=root/f'lemmas/E1052SessionA4gm/Row{row}'
assert dest.is_dir()
(dest/'Checkpoints.lean').write_bytes(raw)
files={str((dest/'Checkpoints.lean').relative_to(root)):raw.decode()}
for i,(a,z) in enumerate(zip(cs,cs[1:])):
 fuel=z['fuel_from_previous'];assert z['cumulative_fuel_budget']==a['cumulative_fuel_budget']+fuel
 s=f'''import lemmas.E1052SessionA4gm.Row{row}.Checkpoints

/-! Exact full-field packed segment {i} for original row{row}.
The generated endpoint is accepted only through this kernel decision. -/
namespace E1052SessionA4gm.Row{row}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem checked{i:03d} : checkPackedSegment WitegSingleExceptions.filter
    {base} 53 .ordinary (2 ^ {cut}) {fuel}
    Checkpoints.{a['name']} Checkpoints.{z['name']} = true := by
  decide +kernel

end E1052SessionA4gm.Row{row}
'''
 p=dest/f'Seg{i:03d}.lean';p.write_text(s);files[str(p.relative_to(root))]=s
lines=[f'import lemmas.E1052SessionA4gm.Row{row}.Binding','import lemmas.E1052SessionA4gm.Row696.Composition']+[f'import lemmas.E1052SessionA4gm.Row{row}.Seg{i:03d}' for i in range(count)]
lines += ['', f'/-! Original row{row} closure from independently checked full-field packed segments.', 'The native witnesses supply only literals. Every edge is checked by kernel reduction,', 'and the exact fuel-composition and decoder bridges retain the original predicate.', 'Certificate authorship is inherited unchanged; proof assembly sess-20261214-0603-a4gm. -/', '', f'namespace E1052SessionA4gm.Row{row}', '', 'open WitegForest', '', 'private theorem complete_cursor_run :', '    packedAdvance WitegSingleExceptions.filter', f'      (WitegRawTerminals.valueAt (makeConfig {base} 53 .ordinary).tailCap', f'        (WitegDyadicFast.fastTable {base} 53 (2 ^ {cut})))', f'      (makeConfig {base} 53 .ordinary) {total} Checkpoints.c000.1 Checkpoints.c000.2 =', f'        some Checkpoints.c{count:03d} := by']
for i,(a,z) in enumerate(zip(cs,cs[1:])):
 f=z['fuel_from_previous']
 lines += [f'  have s{i:03d} := E1052SessionA4gm.Row696.packedAdvance_of_checkPackedSegment',f'    WitegSingleExceptions.filter {base} 53 .ordinary (2 ^ {cut}) {f}',f'    Checkpoints.{a["name"]} Checkpoints.{z["name"]} checked{i:03d}']
 if i>0:
  prev='s000' if i==1 else f'joined{i:03d}'
  lines += [f'  have joined{i+1:03d} := E1052SessionA4gm.Row696.packedAdvance_of_segments',f'    _ _ _ {a["cumulative_fuel_budget"]} {f} Checkpoints.c000',f'    Checkpoints.{a["name"]} Checkpoints.{z["name"]} {prev} s{i:03d}']
lines += [f'  exact joined{count:03d}', '', 'theorem advance_complete :', '    packedAdvance WitegSingleExceptions.filter', f'      (WitegRawTerminals.valueAt (makeConfig {base} 53 .ordinary).tailCap', f'        (WitegDyadicFast.fastTable {base} 53 (2 ^ (cell % 128))))', f'      (makeConfig {base} 53 .ordinary) {total}', '      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)] (cell >>> 7) =', '        some ([], 0) := by', '  exact complete_cursor_run', '', 'set_option maxRecDepth 100000 in', 'set_option maxHeartbeats 30000000 in', f'theorem accepted : WitegNumericInstructions.test .ordinary {base} cell = true := by', f'  apply packed_test_of_advance .ordinary {base} cell {total}', '  · decide +kernel', '  · decide +kernel', '  · decide +kernel', '  · decide +kernel', '  · exact advance_complete', '', f'theorem closed : (searchMode {base} 53 .ordinary).unresolved = 0 :=', f'  WitegNumericInstructions.single .ordinary {base} cell accepted', '', f'end E1052SessionA4gm.Row{row}', '']
s='\n'.join(lines);p=dest/'Accepted.lean';p.write_text(s);files[str(p.relative_to(root))]=s
meta={'status':'EXACT_SOURCE_OBLIGATIONS_NOT_YET_CHECKED','session_id':'sess-20261214-0603-a4gm','claim_commit':'4b348dc5ab605a120d4fa4de85095d257e9b871b','segments':count,'total_actions':total,'encoded_instructions':encoded,'zero_word_terminal_actions':total-encoded,'emitter_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'files':[{'path':k,'bytes':len(v.encode()),'sha256':hashlib.sha256(v.encode()).hexdigest()} for k,v in files.items()]}
(root/'proof-source-manifest.json').write_text(json.dumps(meta,indent=2)+'\n')
print(json.dumps(meta))
