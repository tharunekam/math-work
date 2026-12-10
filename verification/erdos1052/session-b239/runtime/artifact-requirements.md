# Required artifact classes under the unchanged stock checker

Pinned sources inspected:

- Lean/Lake commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` (Lean 4.33.1).
- Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

## Decisive build behavior

The pinned [Lake Build/Module.lean](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/lake/Lake/Build/Module.lean) defines `Module.checkArtifactsExist` to require `.olean`, `.ilean`, and generated `.c`. For a source using the new `module` system it additionally requires `.olean.server`, `.olean.private`, `.ir.sig`, and `.ir`. LLVM bitcode is required only for an LLVM-enabled toolchain.

`Module.recBuildLean` uses this existence check after validating the genuine saved trace. If an output is missing, the stock implementation restores a genuine per-module `.ltar` on a verified input-hash match, or rebuilds the module. It does not accept an existing `.olean` alone. `Module.oleanFacetConfig` goes through `leanArts.fetch`, so choosing an `:olean` target does not avoid this requirement.

`Module.computeExportInfo` includes `.olean.server` and full `.ir` even for command-line builds. Its source explicitly says it does not distinguish server and command-line use here.

The pinned [Mathlib lakefile](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/lakefile.lean) sets `restoreAllArtifacts := true`. It explains that Mathlib expects artifacts in the build directory. Normal cache indirection therefore does not offer a supported way to leave omitted C/editor outputs absent while using this unchanged package configuration.

## Import behavior independently rules out dropping OLean parts

The pinned [Lean Environment.lean](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/Environment.lean) function `readModuleDataPartsOfMod` reads the `.olean`, examines whether it is a module-system module, and then reads `.olean.server` and `.olean.private`. These reads are unconditional for such modules; the function does not skip nonexistent parts.

When the root is a legacy non-`module` file, Lean imports all transitively referenced modules and ignores the intermediate visibility annotations. This applies to the submitted legacy proofs and stock generated submission. Their full original import is not equivalent to a proof-only public-OLean subset.

The IR reader obtains `.ir.sig` and, when that exists, reads `.ir`. The stock Lake build already requires both for module-system modules, so dropping either is outside a reusable unchanged build tree.

## Classification

| Artifact | Required by unchanged Lake module build? | Comment |
|---|---|---|
| `.olean` | Yes | Primary compiled environment. |
| `.olean.server` | Yes for module-system source | Also read by the Lean importer as an OLean part. |
| `.olean.private` | Yes for module-system source | Required for full legacy/import-all environment. |
| `.ir.sig` and `.ir` | Yes for module-system source | Needed by current Lean interpreter/compiler path and tracked by Lake. |
| `.ilean` | Yes | Editor-oriented contents, but stock Lake's artifact completeness check requires the real file. |
| Generated `.c` | Yes | Stock Lake requires this output even when no object/native-library target is requested. |
| Genuine `.trace` | Required to reuse cache | Removing it forces rebuilding; editing it to suppress validation is not a permissible solution. |
| `.hash` companions | Hash cache, not a substitute for outputs | They cannot make a missing required output acceptable. Tiny compared with the payload files. |
| `.setup.json` | Generated setup data | The existing portable caches omit host-specific setup files and let Lake regenerate them. |
| Mathlib `.o`, `.a`, `.so` outputs | Not part of the ordinary Lean-only library target | The pinned Mathlib/FC libraries do not enable precompilation; the official Mathlib cache list does not include these classes. Removing them would not shrink that normal cache. |
| Downloaded `.ltar` copies | Not required after a complete genuine unpacked tree is available | They can restore missing outputs, but keeping only archives does not avoid expansion by stock Lake. No deletion was performed. |

`LeanLibConfig.defaultFacets` defaults to `LeanLib.leanArtsFacet`, and `precompileModules` defaults to false. These defaults are in [LeanLibConfig.lean](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/lake/Lake/Config/LeanLibConfig.lean). A native executable such as the normal `lake exe cache` bootstrap has additional linking requirements; this note does not certify removal of the Lean distribution's static linker inputs during that bootstrap.

## Consequence

No supported recipe was found that drops Mathlib's substantial editor/C/server/private/IR payloads yet retains the unchanged stock `lake build` plus `lake env lean` behavior. The size question must count those genuine unpacked classes. Potential savings are the retained download archives and any unrelated native-linking outputs or source/documentation files in the Lean distribution; exact sizes are a separate measurement. No artifacts were removed or fabricated, no traces were modified, and no large asset was downloaded.

## Static-free cache bootstrap: source-supported, not executed

The normal `lake exe cache get Mathlib` route builds an executable. Pinned [Lake Build/Common.lean](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/lake/Lake/Build/Common.lean), `buildLeanExeSync` and `buildLeanExe`, default `sharedLean` to false and document static linking of Lean. That route needs static linker inputs.

A source-supported alternative, from the complete pinned Formal Conjectures checkout, is:

```sh
lake build +Cache.Main:olean
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib
```

This builds only Lean module outputs and runs the exact cache source in Lean's interpreter. Pinned [Lake Build/Actions.lean](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/lake/Lake/Build/Actions.lean), `compileLeanModule`, invokes `lean` and, when C generation is postponed, `leanir`. C compilation and linking are distinct `compileO`/`compileExe` paths. None is selected by this module-only target. Lake config elaboration likewise evaluates Lean and writes its OLean directly in [Load/Lean/Elab.lean](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/lake/Lake/Load/Lean/Elab.lean), rather than linking a native config executable.

The cache's Lean imports use Lake/Lean and Batteries; cache download/unpack uses external `curl` and bundled `leantar`. Its hashing code excludes core Lean/Std modules from source-file hashing and uses the Lean version in the root hash. All pinned dependency library configurations were checked: none enables precompilation; Aesop explicitly sets `precompileModules = false` because enabling it breaks the Mathlib cache. ProofWidgets has a JavaScript asset prerequisite, not a Lean native-link target. An unrelated default executable in importGraph is not selected by the explicit Cache.Main or required module targets.

Thus the static `.a` archives can be omitted in this bootstrap/check plan at the source-dependency level, provided all existing executable runtime dependencies are retained and no executable/native/precompiled target is introduced. This is not an execution certificate for a trimmed distribution. The exact later stock checks remain unchanged.

Sysroot editor `.ilean` files differ from package `.ilean` files: core modules are already installed and their ILean data is not read by the Lean importer. Package modules are built through Lake's complete-artifact check, which does require their ILean files. The sysroot `.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`, executables and required shared libraries must be counted in the minimal plan. Generated package C/ILean files must still be retained. No size lower bound is asserted by this source inspection alone.
