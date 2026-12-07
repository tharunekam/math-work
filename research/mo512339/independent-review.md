# Independent review of the prime-cyclic counterexample

**Pass for the standalone theorem and its historical verification.** An independently prompted AI reviewer read both Lean files, the original verifier and workflow, and all ten evidence files. This review checked the archived bytes and mathematical statement. The compiler results below come from the original run.

## Source and run identification

The Git tree at source head `112c214b7e5dd7c0a53c874af2e80425f2078c1d` names the following regular-file blobs. Each archived file matches its Git blob ID. The proof and guard also match the SHA-256 digests in the run inputs and result. The verifier and workflow match the SHA-256 digests in the run inputs. [Source tree](ci/source-tree-at-112c214b.txt) · [Run inputs](ci/original-run/inputs.json)

| Original file | Git blob |
|---|---|
| `research/mo512339/PrimeCyclic.lean` | `390ee468c895c75dad50a0c80ad644fb99b69c95` |
| `research/mo512339/Guard.lean` | `e147d3373035a09810ef37732685b5fe2c077a5f` |
| `research/mo512339/verify.py` | `1dc466ac52a78a8342264486c6f09a226ddd10ee` |
| `.github/workflows/research-mo512339-prime-cyclic.yml` | `44c8222b515e287bc5996aa018773a392ca12a26` |

Run `46837302565`, attempt 1, checked test merge `f0db095286d27db53d6dedac5a94873c8b6fbc83`. The trigger, inputs, and result all record this SHA. The original head and the tested checkout contain identical proof and guard blobs. Artifact `15582237730` has ZIP SHA-256 `4d6002498deabe437e88c2d1cdf703f7f1aa2e9c4e8de04223e922d4cd3cf4c6`. Its ten entries match the extracted files byte-for-byte, and all nine checksums listed inside it verify. [Original workflow](ci/original-workflow.yml) · [Evidence ZIP](ci/prime-cyclic-evidence.zip) · [Checksums](ci/original-run/SHA256SUMS)

## Mathematical statement

The guard defines the moment functional and length-three convolution modulo seven independently and checks both definitions by reflexivity. Its theorem uses the root-qualified proof to produce one pair of strictly positive real vectors, of lengths three and seven, with positive input functionals and zero output functional. This same pair violates the lower bound for every positive constant. The statement includes the primality of seven and the strict size condition $2\cdot2+1<7$. [Proof](PrimeCyclic.lean) · [Guard](Guard.lean)

The seven cyclic residuals in the README vanish using $a=t^2-1$ and $(t-1)a=t$. The compiled proof obtains $F(y)=4S(56-S)>0$ with $S=1+t^2+a^2<14$. The README’s separate lower bound $F(y)\ge20$ follows from the positive pair with entries 4 and 5. The scope is Jonathan Love’s prime-modulus cyclic follow-up. [Mathematical account](README.md)

## Historical compiler checks and replay

The verifier checked the formal-conjectures revision, all nine package revisions against its Lake manifest, and the Lean 4.33.1 version and compiler commit. Both Lean processes exited 0. The proof and guard theorems each report exactly `propext`, `Classical.choice`, and `Quot.sound`. The result records standalone kernel verification and `canonical_acceptance: false`. [Proof log](ci/original-run/proof.log) · [Audit log](ci/original-run/audit.log) · [Result](ci/original-run/result.json)

These commands reproduce the verifier’s two compilation steps in a prepared, isolated checkout at the revisions in the run inputs. Start in this archive directory with `OMA_FC` pointing to that checkout and `ELAN_HOME` pointing to its pinned toolchain installation. The guard imports `MO512339PrimeCyclicProof` by name. The copy step preserves the archived source bytes and supplies the module filenames used in the original run. No fresh Lean run was part of this review. [Original verifier](verify.py) · [Proof command](ci/original-run/proof-exit.json) · [Guard command](ci/original-run/audit-exit.json)

```bash
set -eu
source_dir=$(pwd -P)
cd "$OMA_FC"
lib=.lake/build/lib/lean
mkdir -p "$lib"
test ! -e MO512339PrimeCyclicProof.lean
test ! -e MO512339PrimeCyclicAudit.lean
test ! -e "$lib/MO512339PrimeCyclicProof.olean"
cp "$source_dir/PrimeCyclic.lean" MO512339PrimeCyclicProof.lean
timeout --kill-after=30s 1800 "$ELAN_HOME/bin/lake" env lean \
  -o "$lib/MO512339PrimeCyclicProof.olean" MO512339PrimeCyclicProof.lean
cp "$source_dir/Guard.lean" MO512339PrimeCyclicAudit.lean
timeout --kill-after=30s 1800 "$ELAN_HOME/bin/lake" env lean MO512339PrimeCyclicAudit.lean
```

