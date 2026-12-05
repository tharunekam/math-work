"""Bind one measured tree to canonical bytes and the unmodified offline upstream checker."""
from pathlib import Path
import json,zipfile,sys,hashlib
for name in sys.argv[1:]:
 out=Path('native-cases')/name
 base=Path('../w138-bridge-audit/documented');paths=[*sorted((out/'reductions').glob('*.lean'),key=lambda p:len(p.name)),*sorted((out/'proofs').glob('*.lean'))]
 files={str(p.relative_to(out)):p.read_bytes() for p in paths}
 anc=['measured']+(['ft'] if name=='FTT' else [])
 for a in anc:
  p=next((base/a/'reductions').glob('*.lean'));files['reductions/'+p.name]=p.read_bytes()
 targets=[str(p.relative_to(out)) for p in paths]
 sha=lambda b:hashlib.sha256(b).hexdigest()
 manifest={'targets':targets,'sources':{p:sha(b) for p,b in files.items()},'canonical':'ecd11c4acf562aceeae4a14a0a8af77ff66e0ecb'}
 mg=json.dumps(manifest,indent=2)+'\n';(out/'index.json').write_text(mg);files['index.json']=mg.encode()
 z=out/'candidates.zip'
 with zipfile.ZipFile(z,'w',zipfile.ZIP_DEFLATED) as a:
  for key,data in files.items():zi=zipfile.ZipInfo(key,(2026,12,5,0,0,0));zi.compress_type=zipfile.ZIP_DEFLATED;a.writestr(zi,data)
 host=Path('stock/w138-arithmetic-stock.yml').read_text().replace('W138 standard checker for the exact arithmetic-lookup direct candidate','W138 official native '+name+' measured case checks')
 host=host.replace('w138-arithmetic-stock','w138-native-'+name).replace('verification/w138-e107-solver/fast-stock/index.json','verification/w138-e107-solver/native-'+name+'/index.json')
 a=host.index('    strategy:');b=host.index('    runs-on:',a);host=host[:a]+'''    name: Complete native case tree
'''+host[b:]
 host=host.replace('    timeout-minutes: 145','    timeout-minutes: 340').replace('      TARGET: ${{ matrix.target }}\n','')
 host=host.replace('            /verification/w138-e107-solver/fast-stock/\n','            /verification/w138-e107-solver/native-'+name+'/\n            /verification/w138-e107-solver/fast-stock/\n')
 a=host.index('      - name: Bind the single proof');b=host.index('      - name: Restore the exact Lean',a)
 bind='''      - name: Check bytes and canonical prerequisites
        run: |
          set -euo pipefail
          bank=evidence/verification/w138-e107-solver/native-NAME
          mkdir -p result bundle
          echo "ZIPHASH  $bank/candidates.zip" | sha256sum -c -
          unzip -q "$bank/candidates.zip" -d bundle
          cmp "$bank/index.json" bundle/index.json
          test "$(git -C canonical rev-parse HEAD)" = "$CANONICAL"
          test "$(git -C formal rev-parse HEAD)" = "$FORMAL"
          test "$(jq -r '.meta.upstreamCommit' canonical/data/catalog.json)" = "$FORMAL"
          while IFS=$'\\t' read -r blob path; do
            test "$(git -C canonical rev-parse "HEAD:$path")" = "$blob"
          done < evidence/verification/w138-e107-solver/fast-stock/ancestry.tsv
          cp bundle/index.json result/
          jq -r '.packages[] | [.name,.rev] | @tsv' formal/lake-manifest.json > result/package-pins.tsv
          printf '%s\\n' "$CANONICAL" "$FORMAL" "$MATHLIB" "$GITHUB_SHA" > result/revisions.txt
          mkdir -p canonical/proofs
          jq -r '.sources | to_entries[] | [.value,.key] | @tsv' bundle/index.json | while IFS=$'\\t' read -r digest file; do
            test -z "$(git -C canonical ls-tree HEAD -- "$file")"
            echo "$digest  bundle/$file" | sha256sum -c -
            cp "bundle/$file" "canonical/$file"
          done
          jq -r '.targets[]' bundle/index.json | while read -r file; do
            label=$(basename "$file" .lean)
            (cd canonical && python3 -I tools/lint.py "$file" data/catalog.json) > "result/$label.lint.json"
          done
'''.replace('NAME',name).replace('ZIPHASH',sha(z.read_bytes()))
 host=host[:a]+bind+host[b:];a=host.index('      - name: Check the independent packet lemma');b=host.index('      - name: Bind final logs',a)
 check='''      - name: Check each source with the stock offline checker
        run: |
          set -euo pipefail
          toolchain="$RUNNER_TEMP/lean-4.33.1-linux"
          base="$RUNNER_TEMP/w138-rootfs"
          mkdir -p "$base"/{usr,etc,tmp,repo,out}
          for item in bin sbin lib lib64; do ln -s "usr/$item" "$base/$item"; done
          tar -C "$base" -cf - . | docker import - w138-lts-rootfs:local >/dev/null
          jq -r '.targets[]' bundle/index.json | while read -r file; do
            label=$(basename "$file" .lean)
            dest="$PWD/result/$label"
            mkdir -p "$dest"
            cp "canonical/$file" "$dest/submission.lean"
            printf '%s\\n' "bash /repo/tools/check.sh $file /out/verdict.json" > "$dest/command.txt"
            set +e
            timeout -k 20 5300 docker run --rm --network none --read-only --cap-drop ALL \\
              --security-opt no-new-privileges --pids-limit 512 --user "$(id -u):$(id -g)" \\
              --tmpfs /tmp:rw,nosuid,nodev,size=2g,mode=1777 \\
              -v /usr:/usr:ro -v /etc/ld.so.cache:/etc/ld.so.cache:ro \\
              -v "$toolchain:$toolchain:ro" -v "$PWD/canonical:/repo:ro" \\
              -v "$PWD/formal:$PWD/formal:rw" -v "$dest:/out:rw" \\
              -e LANG=C.UTF-8 -e PATH="$toolchain/bin:/usr/bin:/bin" -e OMA_FC="$PWD/formal" \\
              -w /repo w138-lts-rootfs:local bash /repo/tools/check.sh "$file" /out/verdict.json \\
              > "$dest/checker.log" 2>&1
            rc=$?
            set -e
            printf '%s\\n' "$rc" > "$dest/checker.exit"
            cat "$dest/checker.log"
            test "$rc" = 0
            jq -e --arg f "$file" '.file == $f and .verdict == "accepted" and ((.log // "") | test("warning:"; "i") | not)' "$dest/verdict.json"
            echo "Accepted $file"
          done
'''
 host=host[:a]+check+host[b:]
 host=host.replace('-${{ matrix.target }}-','-')
 (out/('w138-native-'+name+'.yml')).write_text(host)
 print(name,len(targets),z.stat().st_size,sha(z.read_bytes()),flush=True)
