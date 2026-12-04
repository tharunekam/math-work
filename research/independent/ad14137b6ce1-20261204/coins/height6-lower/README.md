# Height-six extension to dimension seventeen

The exact gates and unchanged dimension-19 tail give sufficient rooms
2392529/2621440 at dimension eighteen and 2556989/2621440 at dimension
seventeen, both below B. Dimension sixteen has room
2722069/2621440, approximately 1.03839B.

These reuse the complete height-six corridor and the improved height-five
table. The transfer and bin-dual proof are precisely those in
`../height6/HEIGHT_SIX_CORRIDOR.md`. The new lower-height table admits more
protected masks; all three recorded gates have K=0 and their exact covering
bounds are strictly smaller than W. Run `python verify_lower.py` to replay
the arithmetic and the rational recurrence. Its input hashes are recorded
in `lower-corridor-receipt.json`.

This is a paper corridor with executable arithmetic. It is not a complete
solution of MO 489584 and has no Lean root checker receipt.
