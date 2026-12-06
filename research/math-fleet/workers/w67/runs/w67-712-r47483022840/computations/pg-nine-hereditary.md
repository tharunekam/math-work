# Nine-defect hereditary orbit filter (budget 14, native)

This is a conservative extension of the budget-14 six-subset screen, including all eleven unknown classes. Work only with representatives of the preceding size. Any candidate of size s has an immediate subset D of size s−1; a projective transformation takes D to its recorded representative, so some extension of that representative lies in the candidate's orbit. Test every immediate subset of that extension against the complete labelled allowed set, then expand the orbit. Membership is invariant under the projective group. The procedure thus retains exactly all masks satisfying the recursive hereditary condition, not necessarily old-row feasible masks. The 5616 invertible projective transformations are generated from independent normalized columns, with independent signs for columns two and three. All orbit sizes from the six-subset input are checked, and overlapping output orbits are rejected. All masks fit exactly in a JavaScript Number (<2^52); the bit iterator splits at 32 bits.

Input: computations/w67_pg_six_budget14.stdout, blob e1fb92a860650847b25482ba0ff3158cef49d6ef. Executed the exact `hereditary` function in a JavaScript isolate; it returned normally (no OS subprocess exit code). The complete returned stdout is archived. The Node wrapper is supplied for reproduction but was not separately executed. Summary:
```
size=6 reps=91 labelled=327444
size=7 reps=26 labelled=64740 attempts=4186 already=186 new_orbits=26
size=8 reps=7 labelled=7839 attempts=1170 already=34 new_orbits=7
size=9 reps=4 labelled=2860 attempts=308 already=20 new_orbits=4
```
No old-row feasibility search at sizes seven through nine was done by this script. Every remaining mask still requires screening or exact link exclusion. No unrestricted extremal bound, kernel registration or root solution follows.
