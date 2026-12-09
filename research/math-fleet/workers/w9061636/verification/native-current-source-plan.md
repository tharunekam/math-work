# Current Beal native verification

The immutable Lean source commit is `d045bffdfbb3cc8a745f94e44f3ac587a550fcd7`. The check stages all 207 owned Lean files before invoking the compiler in dependency order. The current source has 530 explicit axiom audit roots and no placeholder declarations.

The previous 49-module Linux workflow omitted imported local dependencies from staging. This revision includes the entire current local source closure, verifies every Git blob, and records strict compiler status independently from any warning-only dependency diagnostic. Only complete strict dependency closures count as verified.

The accompanying consolidation manifest compares all 18 owned queued workflow definitions at their exact heads against the new source. Every old audited root is covered by the current file or its documented extracted module. The replacement job cancels an old run only after a fresh API read confirms its recorded head, owned branch, and queued state. Original source commits and workflow definitions remain available.

The exact registered theorem is still in progress. This workflow is a native audit of the current helper developments. Compilation results and the registered global representation bridge remain pending.
