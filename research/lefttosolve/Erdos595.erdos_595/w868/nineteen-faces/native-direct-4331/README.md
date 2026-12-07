# Native replay of the distinguished 19-face host

Compiler: official Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), x86-64 Linux. Exact source commit: `abccf89b8df6ccf2803602eccffc18c7a978f6e9`. The direct checker compared each staged Lean source to its Git blob.

**Observed: four of five modules passed; nine of twelve expected axiom reports passed.** `W868.SmallestNonfold.Nineteen.noThreeColoring` supplies a concrete nonfoldable 19-face family. See its actual name and its axiom set in `NineteenFaceWitness.stdout`. `NineteenCoverData` is data only.

The final `NineteenCover` process was terminated by signal 9 after 126.93 seconds, with an empty stdout and no object. The reason for the termination is not established. The three expected cover declarations therefore do not have a pass from this replay. This does not prove a global minimum or the original infinite Erdős problem.

An empty `.stdout` means the observed byte stream was empty; it is not a passing axiom audit. Raw source, stdout, executable, command, and output fingerprints are recorded in the per-module JSON files. `direct_replay.py` is the script as executed in the original staged workspace.
