# Group883 original-artifact reader

The bound reader is limited to actual activation `4977ab7aa8f19296019e3f7c2e14e1adf1cec32a`, run49222720838, attempt1, job151427834213 and workflow453052842. Independent direct run/job metadata matched these identities while the run was in progress. Actual activation controls and all ten source blobs match the frozen request.

The independently reviewed Group716 reader is the preserved baseline. Its exact Group883 adaptation is recorded in `reader-adaptation.unbound.json` and `.patch`. `audit_artifact.unbound.py` remains byte-identical with `BOUND=False` and zero identities; it refuses before metadata or ZIP reads. The bound copy differs from that draft only by six identity assignments, recorded in `reader-binding.patch`.

All118 guards and the complete6/14/16/28/34 inventory remain required, along with109 trusted inputs and exact source/runtime/import/object/type/ordered-axiom checks. Group883 has stock hypothesis counts `[4,2,3,0,0,0]` and may close only fourth-quadrant.H2 for `[883,990)`. No artifact or new Lean acceptance is claimed by this preparation.

After independent reader review and actual job completion, provide the separately fetched final run/job/artifact API metadata and original ZIP:

```sh
python3 audit_artifact.py /absolute/path/original-artifact.zip --metadata /absolute/path/direct-final-metadata --sources /absolute/path/result-review/sources --report /absolute/path/independent-audit.json --text-output /absolute/path/authenticated-text
```
