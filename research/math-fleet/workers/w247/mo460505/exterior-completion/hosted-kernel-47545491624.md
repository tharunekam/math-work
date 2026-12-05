# Official Lean 4.33.1 receipt for all eight exact physical hulls

At source fbc23a1346a90f960d0fb211d8d48c901684e858, Actions run 47545491624, kernel job 145753064965, loaded the pinned official Lean 4.33.1 distribution and checked CubeData, the nine Case files, CubeAnswer, RowClosure, all eight ActualSection files and ActualAnswer. The raw log reports both `W247.Cube.allActualSectionsClosed` and `W247.Cube.eightExactHulls` with only `propext` and `Quot.sound`. Every `W247.Cube.generateActual` declaration for the eight sections reports only `propext`.

The later Exterior2 input failed to parse at its line 8 because the declaration used the reserved keyword `section` as an identifier. The accepted hull checks had already finished. The job stopped before Exterior3. The current repair renames that declaration and its references to `sectionDirections` in both exterior files. The mathematical statements and binary decision proofs otherwise have identical source. The earlier artifact is 15949554010, SHA-256 25214fc27703fe40c845647c316ddc9752562bdf2c567cf40d12c75063d4addd.

https://github.com/tharunekam/math-work/actions/runs/47545491624/job/145753064965
