# Fixed spokes in the final five-circle eight-chord angular family

Let five unit points realize eight distinct squared chord lengths in the last three-parameter angular family. Four of the points can be written p,p⁻¹,q,q⁻¹; their four internal squared distances are called fixed. The other four squared distances are those from the fifth pin r to the reflected core. Assume the standing candidate bounds of at most four collinear points and at most five concyclic points, the board realizes at most eight distances, and it has at least seventeen sites.

Every site outside the circle and outside the core reflection axis has exactly **one or two** fixed spokes to the four core pins, counted with multiplicity.

| Number of fixed spokes | Result | Canonical ordinary receipt |
| --- | --- | --- |
| 0, all moving lengths distinct | Three-cycle is the sole off-circle permutation type. Maximum seven extras. | 326019190b3694810668edc0d765ef7c2224dd78 |
| 0, one moving length repeated | Four possible cross bisectors, 24 words after normalization. Maximum ten extras. | 2f6415c18784b46c5ff468d88f3102abf21a704c |
| 2, both fixed lengths shared by a known core site at the same two anchors | The only off-circle candidate is a chord reflection. Maximum ten extras. | 3f756d5cce866f00e7afde7e22f46de030f1d4ce |
| 3 | All 48 normalized seeds. Maximum eleven extras. | 958dcdbd2473e4b4ddc7a3ebf2d65d451e078916 |
| 4 | All 72 fixed words. Maximum eight extras. | ccf0094a4392f4e63390a08720f0729fbbac9c87 |

The five unit pins are separate from the extras in each bound. The number of sites off both the circle and the reflection axis is at least eight. These sites therefore provide at least eight incidences with fixed chord lengths at the four core pins. The no-antipode reduction is 16dcd323df628cd819b3ab6afabb109dfa3e68c4 and the torsion-core exclusion is 6f86e408533769c18b6b93267f2b613ce647480c. The unrestricted one-/two-fixed sector remains open. The computational exclusions in this table are exact ordinary certificates. ReflectedCoreChord.lean contains the raw two-anchor reconstruction and common radial resultant; formal completion of the unrestricted Erdős statement remains separate.
