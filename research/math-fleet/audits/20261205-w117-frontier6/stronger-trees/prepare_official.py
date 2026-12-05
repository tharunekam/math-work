"""Create the exact auxiliary kernel check for the two strengthened mathematical subcases."""
from pathlib import Path
import hashlib
D=Path(__file__).resolve().parent;R=D.parent
wf=(R/'fast-propagation/kernel.yml').read_text()
wf=wf.replace('Verify the direct 17-guard original-row bitset certificate in Lean','Verify both strengthened frontier-six exclusions against the original CNF')
start=wf.index('    paths:');end=wf.index('\npermissions:',start)
wf=wf[:start]+"    paths: ['.github/workflows/w117-frontier6-strengthened.yml','research/math-fleet/audits/20261205-w117-frontier6/stronger-trees/strong-source.sha256']"+wf[end:]
wf=wf.replace('timeout-minutes: 75','timeout-minutes: 150')
a=wf.index('      - name: Check all 559');b=wf.index('          git -C evidence rev-parse HEAD',a)
wf=wf[:a]+'''      - name: Verify all 4,580 original contradictions and extract exact checked module fragments
        run: |
          set -euo pipefail
          mkdir receipts
          p=evidence/research/math-fleet/audits/20261205-w117-frontier6
          s="$p/stronger-trees"
          f=evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf
          c16="$s/rTTTTT-delete--275/F6Strength16.lean"
          c15="$s/rFTTTT-delete--274/complement-15/F6Strength15.lean"
          (cd "$p" && sha256sum -c stronger-trees/strong-source.sha256) | tee receipts/input-readback.txt
          h16=$(sha256sum "$(dirname "$c16")/hinted-independent.json" | cut -d' ' -f1)
          h15=$(sha256sum "$(dirname "$c15")/hinted-independent.json" | cut -d' ' -f1)
          python3 "$s/independent.py" --formula "$f" "$c16" "$c15" | tee receipts/all-original-rows.jsonl
          test "$(sha256sum "$(dirname "$c16")/hinted-independent.json" | cut -d' ' -f1)" = "$h16"
          test "$(sha256sum "$(dirname "$c15")/hinted-independent.json" | cut -d' ' -f1)" = "$h15"
          python3 "$s/stage_sources.py" formal "$c16" "$c15" > receipts/factored-sources.json
          printf '%s  %s\\n' 62e60c00d039db100a23a8336fc8daf1c8cfb5edc67f9ac10f63039cadef7664 receipts/factored-sources.json | sha256sum -c -
'''+wf[b:]
wf=wf.replace('          cp "$p"/bit-propagation/{F6BitPropagation,F6Geometry,F6DecisionTree,F6CompactCase,F6CanonicalAdapter}.lean formal/','''          cp "$p"/bit-propagation/{F6BitPropagation,F6Geometry,F6DecisionTree}.lean formal/
          cp "$p"/bit-propagation/row-mask/{F6MaskedRows,F6HintedRows}.lean formal/
          cp "$s"/{F6OriginalModel,F6StrongOriginal}.lean formal/
          python3 - <<'PYMODS'
          from pathlib import Path
          import json
          groups=json.loads(Path("receipts/factored-sources.json").read_text())
          mods="KernelBridge ResidualCases SparseCore F6BitPropagation F6Geometry F6DecisionTree F6MaskedRows F6HintedRows F6OriginalModel".split()
          for group in groups:mods.extend(group["modules"])
          mods.append("F6StrongOriginal")
          assert len(mods)==len(set(mods))==68
          Path("receipts/modules.txt").write_text("\\n".join(mods)+"\\n")
          PYMODS''')
wf=wf.replace('Compile and evaluate the direct compact certificate and original CNF adapter','Kernel-check every strengthened source theorem and both unaugmented original-CNF conclusions')
a=wf.index("          mods='KernelBridge");b=wf.index('          for m in $mods;',a)
wf=wf[:a]+'''          mods=$(cat ../receipts/modules.txt)
          export LEAN_PATH="$(pwd):$(lake env printenv LEAN_PATH)"
'''+wf[b:]
a=wf.index("          grep -F 'Green17FastPropagation.F6.Compact.closed'");b=wf.index('          if grep -E ',a)
wf=wf[:a]+'''          grep -F 'Green17Bridge.FrontierSix.direct_rTTTTT_from_16' ../receipts/F6StrongOriginal.log
          grep -F 'Green17Bridge.FrontierSix.direct_rFTTTT_from_15' ../receipts/F6StrongOriginal.log
'''+wf[b:]
wf=wf.replace('W117-direct-17-guard-bit-kernel','W117-frontier6-stronger-original-kernel')
(D/'strengthened-kernel.yml').write_text(wf)
relative={}
for m in ['F6BitPropagation','F6Geometry','F6DecisionTree']:relative['bit-propagation/'+m+'.lean']=R/'fast-propagation'/(m+'.lean')
for m in ['F6MaskedRows','F6HintedRows']:relative['bit-propagation/row-mask/'+m+'.lean']=R/'fast-propagation/row-mask'/(m+'.lean')
for p in ['stage_sources.py','independent.py','F6OriginalModel.lean','F6StrongOriginal.lean']:relative['stronger-trees/'+p]=D/p
for d,n in [('rTTTTT-delete--275',16),('rFTTTT-delete--274/complement-15',15)]:
 for f in [f'F6Strength{n}.lean','receipt.json','proof.ptree.gz','hinted-independent.json']:relative[f'stronger-trees/{d}/{f}']=D/d/f
(D/'strong-source.sha256').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+n+'\n' for n,p in sorted(relative.items())))
