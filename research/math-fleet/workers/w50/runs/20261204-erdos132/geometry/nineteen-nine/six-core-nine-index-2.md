# Second refinement of the moving six-core index

The first profile pass in `six-core-nine-profile-bound-1.json`, pinned to e7b9f7256afe2905011f55c56fc3d7dddd2e452a, excludes the five templates 2, 82, 282, 295, 6162. Each has an empty complete six-spoke domain under the first refined index. Their removal leaves 537 templates in `six-core-nine-index-2.json`.

The new profile pass uses only this second index. It records every template, three surviving profiles when present, and the complete search whenever fewer than three profiles exist. A point is determined by its distances to the noncollinear six-site core. Six collinear sites are excluded by `collinear-six-eight-seven-nine.md`. Therefore three outsiders require three distinct full profiles.

Every removal uses a strictly earlier committed index. The proof remains conditional on a fourteen-site eight-distance subboard of a nineteen-site nine-distance configuration with at most one rare distance. The root Lean proof remains pending.
