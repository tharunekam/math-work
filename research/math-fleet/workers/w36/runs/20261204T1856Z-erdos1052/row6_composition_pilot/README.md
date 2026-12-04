# Row6 kernel composition pilot

This verified engineering pilot checks a real twelve-node subtree from Mason Hargrave's v6 `Row6Cert52` certificate. It demonstrates state-indexed, compositional kernel checks with opaque child theorem references. It does not prove the full certificate, its named ancestor, checker soundness, a new catalog target, or Erdős 1052.

## Verified result

The top theorem is:

```lean
theorem Row6.CompositionPilot.cert_011_ok :
    Row6.check pilotParams cert_011 [] 2 26 25 7 = true
```

Here `pilotParams = ⟨5, 2, 8796093022208⟩`, exactly the original `⟨5,2,2^43⟩`. The subtree has three real `.K` branching nodes, five `.A` advances, three `.T` leaves, and one `.O` leaf. Its initial branch checks the following normalized states:

| Branch | Roots | Capacity | Numerator | Denominator | Lower bound |
| --- | --- | ---: | ---: | ---: | ---: |
| Parent | `[]` | 2 | 26 | 25 | 7 |
| Include 7 | `[7]` | 2 | 208 | 175 | 8 |
| Exclude 7 | `[]` | 2 | 26 | 25 | 8 |

The separate parent module rewrites only its own node definition, applies `branch_of_children`, checks the local guard with `decide +kernel`, and supplies imported child theorems. Its printed proof term explicitly contains:

```lean
branch_of_children ...
  (id cert_008_ok) (id cert_010_ok)
```

Every generated child theorem also has concrete list and numeral arguments. `.A` and `.K` parents compose previously proved checks; only local guards and terminal nodes use `decide +kernel`. No parent invokes whole-subtree `decide`.

## Resource and axiom receipt

All six modules compiled with Lean **4.33.1**, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, using:

```text
lean -j1 -M2048 -DwarningAsError=true -o MODULE.olean MODULE.lean
```

The runner enforces a 50-second wall timeout per module and measures peak resident memory with POSIX `wait4` on Linux.

| Module | Seconds | Peak RSS, KiB |
| --- | ---: | ---: |
| ThmAChecker | 2.033024 | 501,524 |
| Row6Checker | 1.480269 | 503,620 |
| Row6Compose | 1.255775 | 497,956 |
| Row6PilotData | 0.799287 | 491,112 |
| Row6PilotChildren | 0.841309 | 525,848 |
| Row6PilotParent | 0.699805 | 494,368 |

All exit statuses are zero. The twelve subtree theorems and two composition lemmas have **no axiom dependencies**, as reported by Lean. There is no `sorry`, `admit`, custom axiom, or `native_decide` outside comments. No Mathlib module was imported or compiled.

`pilot.receipt.json` contains exact commands, source hashes, complete stdout/stderr, resource observations, and all fourteen axiom reports. Compilation took place in the isolated scratch directory recorded there. The deliverable sources and scripts were copied afterward and checked byte-for-byte against those recorded hashes.

## Provenance

Primary record: <https://zenodo.org/records/24734755>.

The selected subtree is nested inside the original definition `c5e2_s858` in `Row6Cert52_v.lean`, reached by the constructor path:

`right → advance → advance`

The generator independently parses that source definition, finds exactly one matching subtree, and derives the incoming state from the original root data. The complete smallest original named definition expands to 3,011 nodes, so this pilot assigns new local names to twelve exact source nodes. It does not represent a verification of any entire original named definition.

`Row6Checker.lean` and `ThmAChecker.lean` are byte-identical copies of the primary sources. The `source_fixture/` directory retains the exact source files needed to reproduce extraction, including the original final shard and root declaration. Those two data files are **not** in the compile list. In particular, the original monolithic `cert_c5e2_ok := by decide +kernel` is never compiled by this pilot.

`pilot.provenance.json` records primary-source hashes, the exact subtree location, every normalized state, child relationships, and the two opaque child declarations used by the parent. `pilot.selection.json` preserves the source-analysis agent's original selection record. The generator does not assume that any guard is correct; the generated Lean proofs check them.

## Reproduce

Use Python on a POSIX system and an available Lean 4.33.1 executable. From this directory:

```bash
python generate_pilot.py --source-dir source_fixture --selection pilot.selection.json --output-dir .
python check_pilot.py
```

The runner prepends this directory to `LEAN_PATH` and compiles only the six modules listed in its source. It writes local `.olean`, log, and receipt files. The source fixture, parser input, generator, and proof modules are all included; no full certificate download or Mathlib rebuild is required for this reproduction.

## Limits of the result

The successful pilot establishes that the specified opaque-child composition mechanism works in this exact toolchain under the stated resource caps. It does not establish a resource bound for the full 265,010-node certificate. Large individual candidate guards can still require separate decomposition, and a full port must account for every source state and transition, module batching, and the original checker soundness theorem. No claim about future `3^5` or `3^7` certificates follows from this isolated Boolean check.
