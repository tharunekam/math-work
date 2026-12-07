# Specimen 323, fourth and later native planes in case 172

The search assumes (D(1297)=33). Its roots are the 12 three-plane records of original case 172 in `../plan-455-next-native-supports.json`. The SHA-256 of that file is `3cd24e68af5a154384562e4d0cafe1818bc83b56114aa3c804206488a2f2c27b`. The initial request pins the full research checkout at `aac38f178e2ebcdbb83d4a045454ef92619b0537`. The separate three-plane search can independently retire a root with its own complete certificate. This job starts at the fourth mandatory native plane.

For each rooted assignment, the selector audits the entire native universe at one remaining support, retains every locally compatible row, and saves the signed reason for every rejection. Each retained row is tested by conditional geometric closure. An unresolved row becomes a new root whose next split covers another previously unfixed mandatory native support. A signed selection on all 36 supports is retained separately for full ambient verification. A finite rejection in this run applies only under its recorded hypotheses.

The initial request is `requests/initial.json`. Run [47751781773](https://github.com/tharunekam/math-work/actions/runs/47751781773) was triggered at `125c4d04c8e92ff9528aa3a639a263ca5826b999`. The publisher stores the compressed scientific state in `state.json` on the W102 worker branch. It commits the new state through GitHub’s Contents API, supplying the predecessor blob SHA. After a conflict or a transient API failure it reads the live blob to distinguish an already committed result, an unrelated branch update, and a competing change to this same state. Each mathematical unit is one full signed split, one tested retained assignment, or one evidenced retirement. A terminal run keeps every positive geometric witness and any unresolved complete signed selections.

## Resuming an unfinished run

Read the current branch version of `state.json` and its Git blob ID. Inspect the hosted run status and the checkpoint's completion flag. If the prior run stopped with work outstanding, add exactly one new file `requests/<CURRENT_STATE_BLOB>.json` with the contents below, substituting that blob for the placeholder. The dedicated commit subject must start with `mo-460505 w102: request fourth-host world172 `. An old blob, a second request for an already consumed predecessor, or a completed state requires no further search.

```json
{
  "world": 172,
  "source_commit": "aac38f178e2ebcdbb83d4a045454ef92619b0537",
  "plan_sha256": "3cd24e68af5a154384562e4d0cafe1818bc83b56114aa3c804206488a2f2c27b",
  "previous_blob": "<CURRENT_STATE_BLOB>"
}
```

The workflow reserves a single runner for this case and publishes only after genuine progress. Its first mathematical selection was checked in development against the recorded 696-row support-29 control from a separate geometry. A transport fixture independently traversed 24 units, resumed from the 23-unit checkpoint, and performed zero work after the final checkpoint. Individual hosted results can be read from the committed state.
