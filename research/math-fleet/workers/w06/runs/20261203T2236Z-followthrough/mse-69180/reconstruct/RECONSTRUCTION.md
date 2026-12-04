# A vZome realization of the Perkel graph

The full-model opening view is `Perkel-57.vZome`. The model contains 57 visible solid connectors and 171 visible single struts. All coordinates and lengths are exact in ℚ(φ), where φ²=φ+1. Seventeen of the named direction families in the original 2011 file are used. The native history reaches every endpoint with two standard size presets and joins the required endpoints. The sequences of temporary construction edits are available through the ordinary vZome history.

## Graph and coordinates

`witness-solid-phi4.json` gives integer coefficient pairs [a,b] for a+bφ and a stable edge list. The ID of an edge in all geometric certificates is its zero-based position in this list. Every edge is stored as (u,v) with u<v. Each vertex includes its label (i,j) in ℤ/3×ℤ/19. Independent comparison against Brouwer's description checks all 1,596 unordered vertex pairs. An edge joins (i,j) to (i+1,k) exactly when $(k-j)^3 = 2^{6i}$ in ℤ/19. [Brouwer's Perkel graph](https://aeb.win.tue.nl/graphs/Perkel.html)

The file `witness-solid-phi4-struts.json` gives the direction family, rotation, sign and positive multiplier for every edge. The native-pose files additionally give the actual orientation of the polygon mesh, the selected endpoint and the raw native axial length. Mesh prototypes can use a different base orientation from the named orbit prototype. The pose files give both rotation indices in the maintainer's catalogue.

## Replaying the native histories

`witness-solid-phi4-native.vZome` is the short, direct edit history. It builds each final edge with one native StrutCreation. `witness-solid-phi4-preset-join.vZome` gives the stock-preset construction. The latter explicitly joins each pair after constructing the nodes using only the supershort and short presets. `Perkel-57.vZome` presents this preset construction with a camera that fits the whole model. `HISTORICAL_LENGTHS.md` gives the control and source evidence.

`Replay.java` opens a model with the official vZome core JAR and a throwing failure handler. It exports exact visible coordinates plus a native VEF snapshot. `NativePoses.java` separately extracts the actual rendered poses, vertices and polygon faces. `verify_native_poses.py` compares each geometric polygon against the published exact solid-connector mesh, up to cyclic relabelling and traversal direction. Every polygon cycle of every one of the 228 visible objects matches. `check_preset_history.py` checks that both histories have exactly the same final graph, faces and poses. [Core 0.14.0](https://github.com/vZome/vzome-core/releases/tag/0.14.0) · [Published solid geometry](https://gist.github.com/vorth/b6294348ebfb7846d7cbe29f1ec38b9f)

The stock Java JAR has SHA-256 `0d697818fc017858f38641f72ff57899df4bca319a7ed987801b7968471e557d`. The release tag's source commit is `4949704f0de0d598fd6c5f2535fececb086b3471`. The runtime classpath also included javax.vecmath 1.5.2, ANTLR runtime 4.5 and Jython 2.7-b4.

## Original drawing and search

The 204-edit 2011 drawing reopens with the same abstract graph. Its 513 linear direction constraints have rank 167 over the golden field. A matching modular minor gives the lower bound, while three translations and uniform scale give the upper bound. Consequently retaining every edge's original direction would permit only translation and dilation. The new construction changes directions while staying inside the named catalogue. The original file SHA-256 is `756ba39925a292d3c2caac0f40143dd2d97037e4bb14e265a091e85ed76e886e`. Its exact vertex set and connectivity are in `geometry.json`. [Ed Pegg's original model](https://www.mathpuzzle.com/57cell.vZome) · [2011 problem](https://math.stackexchange.com/questions/69180/can-the-57-cell-be-made-in-vzome-without-strut-crossings)

The exact physical separation report and certificates are in the adjacent `source-review` directory. They use the publicly available solid-connector style that matches the actual re-opened final models.
