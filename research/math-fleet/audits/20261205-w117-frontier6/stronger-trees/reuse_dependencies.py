"""Bind three canonical base objects to the independently verified 43-module archive."""
from pathlib import Path
wf=Path(__file__).with_name('strengthened-kernel.yml')
s=wf.read_text().replace('permissions:\n  contents: read','permissions:\n  contents: read\n  actions: read')
s=s.replace('      - name: Verify all 4,580 original contradictions and extract exact checked module fragments\n        run:', '      - name: Verify all 4,580 original contradictions and extract exact checked module fragments\n        env:\n          GH_TOKEN: ${{ github.token }}\n        run:')
target='          cp "$p"/bit-propagation/{F6BitPropagation,F6Geometry,F6DecisionTree}.lean formal/'
assert target in s
reuse='''          z="$RUNNER_TEMP/w117-strong-previous.zip"
          if test -f "$p/kernel-receipts/strong-child-47513139978.zip"; then
            cp "$p/kernel-receipts/strong-child-47513139978.zip" "$z"
          else
            curl -fsSL --retry 3 -H "Authorization: Bearer $GH_TOKEN" -H 'X-GitHub-Api-Version: 2022-11-28' "$GITHUB_API_URL/repos/$GITHUB_REPOSITORY/actions/artifacts/15931756344/zip" -o "$z"
          fi
          python3 - "$z" <<'PYOBJ'
          from pathlib import Path
          import hashlib,io,tarfile,sys,zipfile
          sha=lambda b:hashlib.sha256(b).hexdigest()
          raw=Path(sys.argv[1]).read_bytes()
          assert len(raw)==18819462 and sha(raw)=='c4c6fbd8ec21e270f2d433494bd7ebcf153c88803dc61c58b981f11163de4224'
          z=zipfile.ZipFile(io.BytesIO(raw))
          assert z.read('source-commit.txt').decode().strip()=='3497749428febc74dc7ced4983234e665a048a49'
          bundle=z.read('exact-kernel-sources-and-objects.tar.gz')
          assert sha(bundle)=='9fe6e20d1b91bcef9b71b99b45e45b2458a8e2706c67640b40bb841292b13c75'
          expected={n:h for h,n in (l.split() for l in Path('receipts/expected-base-objects.sha256').read_text().splitlines())}
          found=set()
          with tarfile.open(fileobj=io.BytesIO(bundle),mode='r|gz') as t:
              for m in t:
                  if m.name in expected:
                      b=t.extractfile(m).read()
                      assert sha(b)==expected[m.name]
                      Path('formal',m.name).write_bytes(b);found.add(m.name)
          assert found==set(expected) and len(found)==3
          PYOBJ'''
s=s.replace(target,reuse+'\n'+target)
start=s.index('            /usr/bin/time -f');end=s.index('            sha256sum "$m.olean"',start)
s=s[:start]+'''            case "$m" in
              KernelBridge|ResidualCases|SparseCore)
                printf 'Reused exact accepted object from run 47513139978\\n' > "../receipts/$m.log"
                ;;
              *)
                /usr/bin/time -f 'seconds=%e max_rss_kb=%M exit=%x' -o "../receipts/$m.time" lean -j1 -o "$m.olean" "$m.lean" > "../receipts/$m.log" 2>&1
                ;;
            esac
'''+s[end:]
s=s.replace('            echo "lean -j1 -o $m.olean $m.lean" >> ../receipts/commands.txt','            case "$m" in KernelBridge|ResidualCases|SparseCore) echo "Reuse $m.olean from authenticated 47513139978" ;; *) echo "lean -j1 -o $m.olean $m.lean" ;; esac >> ../receipts/commands.txt')
wf.write_text(s)
