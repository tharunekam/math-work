"""Construct the checked hosted run for two stronger full guards and a third historical terminal."""
from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;S=D.parent;R=S.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
original=(S/'strengthened-kernel.yml').read_text()
original=original.replace('Verify both strengthened frontier-six exclusions against the original CNF','Verify two broader original exclusions and the full historical rTTTFT terminal')
original=original.replace('w117-frontier6-strengthened.yml','w117-frontier6-three-new.yml').replace('stronger-trees/strong-source.sha256','stronger-trees/second-round/three-sources.sha256')
a=original.index('      - name: Verify all 4,580 original');b=original.index('          git -C evidence rev-parse HEAD',a)
original=original[:a]+'''      - name: Bind 7,833 terminal contradictions and 124,484 geometric row visits to the three exact original guards
        env:
          GH_TOKEN: ${{ github.token }}
        run: |
          set -euo pipefail
          mkdir receipts
          p=evidence/research/math-fleet/audits/20261205-w117-frontier6
          s="$p/stronger-trees"
          u="$s/shared-units"
          n="$s/second-round"
          f=evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf
          test "$(sha256sum "$f" | cut -d' ' -f1)" = 0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729
          (cd "$p" && sha256sum -c stronger-trees/second-round/three-sources.sha256) | tee receipts/input-readback.txt
          d14="$n/fourteen/compact"
          d15="$n/fifteen/compact"
          d28="$n/depth-five-rTTTFT/compact"
          python3 "$u/independent.py" --formula "$f" "$d14" "$d15" "$d28" | tee receipts/original-rows.txt
          python3 "$u/read_lean.py" "$d14/F6Shared14.lean" "$d15/F6Shared15.lean" "$d28/F6Shared28.lean" | tee receipts/emitted-lean-numerals.txt
          (cd "$p" && sha256sum -c stronger-trees/second-round/three-sources.sha256) > receipts/generated-readback.txt
          python3 "$u/portable_stage.py" formal "$d14/F6Shared14.lean" "$d15/F6Shared15.lean" "$d28/F6Shared28.lean" > receipts/factored-sources.json
          cmp "$n/portable-stage-manifest.json" receipts/factored-sources.json
'''+original[b:]
original=original.replace('          if test -f "$p/kernel-receipts/strong-child-47513139978.zip"; then','''          if test -f "$p/kernel-receipts/strong-child-47513139978-parts/manifest.json"; then
            cat "$p"/kernel-receipts/strong-child-47513139978-parts/part-*.bin > "$z"
          elif test -f "$p/kernel-receipts/strong-child-47513139978.zip"; then''')
original=original.replace('          cp "$s"/{F6OriginalModel,F6StrongOriginal}.lean formal/','''          cp "$s"/F6OriginalModel.lean formal/
          cp "$u"/{F6SharedPropagation,F6SharedStages}.lean formal/
          cp "$n"/F6NewOriginalThree.lean formal/''')
original=original.replace('F6MaskedRows F6HintedRows F6OriginalModel','F6MaskedRows F6HintedRows F6SharedPropagation F6SharedStages F6OriginalModel').replace('mods.append("F6StrongOriginal")','mods.append("F6NewOriginalThree")')
records=json.loads((D/'portable-stage-manifest.json').read_bytes());count=12+sum(len(r['modules']) for r in records);assert sum(r['original_conflicts'] for r in records)==7833 and sum(r['geometry_rows'] for r in records)==124484
original=original.replace('len(set(mods))==68','len(set(mods))=='+str(count))
original=original.replace('Kernel-check every strengthened source theorem and both unaugmented original-CNF conclusions','Kernel-check all 412 numerical blocks and the three unchanged original-CNF conclusions')
assert sum(r['groups'] for r in records)==412
a=original.index("          grep -F 'Green17Bridge.FrontierSix.direct_rTTTTT");b=original.index('          if grep -E',a)
original=original[:a]+''.join("          grep -F 'Green17Bridge.FrontierSix."+key+"' ../receipts/F6NewOriginalThree.log\n" for key in ['historical6_rFTTTT_from_fourteen','historical6_rTTTTT_from_fifteen','historical6_full_rTTTFT'])+original[b:]
original=original.replace('W117-frontier6-stronger-original-kernel','W117-frontier6-new-14-15-and-third-terminal')

(D/'three-new.yml').write_text(original)
paths={}
for x in ['F6BitPropagation','F6Geometry','F6DecisionTree']:paths['bit-propagation/'+x+'.lean']=R/'fast-propagation'/(x+'.lean')
for x in ['F6MaskedRows','F6HintedRows']:paths['bit-propagation/row-mask/'+x+'.lean']=R/'fast-propagation/row-mask'/(x+'.lean')
for x in ['F6OriginalModel.lean','shared-units/F6SharedPropagation.lean','shared-units/F6SharedStages.lean','shared-units/independent.py','shared-units/read_lean.py','shared-units/portable_stage.py','second-round/F6NewOriginalThree.lean','second-round/portable-stage-manifest.json']:paths['stronger-trees/'+x]=S/x
for n,tag,anchor in [(14,'fourteen','repair-summary.json'),(15,'fifteen','repair-summary.json'),(28,'depth-five-rTTTFT','origin.json')]:
 for x in [anchor,'verified.ptree.gz','compact/tree.json','compact/selection.json','compact/independent.json','compact/lean-independent.json','compact/F6Shared'+str(n)+'.lean']:
  paths['stronger-trees/second-round/'+tag+'/'+x]=D/tag/x
(D/'three-sources.sha256').write_text(''.join(sha(p)+'  '+k+'\n' for k,p in sorted(paths.items())))
print('modules',count,'source files',len(paths),'job sha',sha(D/'three-new.yml'))

