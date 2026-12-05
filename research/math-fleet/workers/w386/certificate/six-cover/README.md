# Six ordered views of one fifteen-point set

The explicit integer seed and six similarity matrices are in `../planar/six-lists.json`. Each matrix sends the seed to a configuration ordered by its new first coordinate. The six resulting ordered lists cover all 48 prescribed sign restrictions. Six is optimal even for arbitrary ordered colorings. For each case choose deletions 7 and 15. Every pair of these six demands forces opposite signs on at least one shared triple, so any one coloring can satisfy at most one demand.

`node ../planar/six-similarities.js` independently verifies the frozen six lists and also returns six smaller integer matrices for the same seed. For those matrices the largest coefficient in absolute value is 39. The bounded search verifies that with this seed, integer similarity matrices bounded by 38 admit no six-view cover. This coefficient bound is specific to the listed seed. The globally optimal number of views follows from the six pairwise incompatible demands and the displayed realization.

The Lean generator and replay driver in this directory are staged for native verification. Their frozen input has SHA-256 `c8058bd660642b37af55814dc715e2ec24e98fcfc754900a601f0e978bec0cea`.
