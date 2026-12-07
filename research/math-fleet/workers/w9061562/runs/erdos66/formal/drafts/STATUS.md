# Pending Lean elaboration

These three research sources have no recorded kernel verdict at this checkpoint. They are excluded from the verified-source count. The stock Lean target is 4.33.1. The files use only Init. Compile each with `lean -j1 -DautoImplicit=false -DwarningAsError=true FILE.lean` and inspect its printed axiom reports before promoting it. The arithmetic product identities have also been compared to direct enumeration at 33,801 targets across 300 list pairs, including empty inputs and repeated entries.
