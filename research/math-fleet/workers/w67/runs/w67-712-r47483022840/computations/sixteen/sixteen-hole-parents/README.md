# Inputs for the sixteen-hole sixteen-colour case

At E334 and A90 on sixteen vertices the convexity bound on fork counts leaves at most 16 exceptional holes. No restriction can contain more than 30 blank pairs, since the whole template contains precisely 30. On n vertices its arc threshold is therefore max(0, n(n−1)/2−30).

The ordinary deletion averages require an E172 thirteen-set to have a twelve-point deletion at size 133 or above. Every such deletion admitting these two hereditary bounds occurs in the 229,656 indexed parents reproduced by this packet. The higher ordinary rosters and the five-point initial exhaustive scan are the ones used for the separately checked eleven-hole proof. At the new threshold, the E100 eleven-point layer comprises 160,532 types, the E133 twelve-point layer comprises 224,742 types, and the E134 through E136 layers add 4,914 admissible types.

Run `JOBS=3 python3 verify.py` in a writable checkout. It reconstructs the prior ordinary prelude, compares full per-batch enumeration and direction-filter hashes, and checks both new normalized roster hashes. Files order11.jsonl and order12.jsonl cover all input indexes as contiguous batches. The two new layers are complete. The E172 and E218 searches use their outputs separately.
