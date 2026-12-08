# Sparse height tags for mixed-radix Sidon words

The old words reserve the interval (q,2q) at every active coordinate. Their sum determines how many word lengths reach each coordinate. The new words put the discrete-log payload in [0,q) and recover the two lengths from their first and second moments. Every prime coordinate has radix 2q. At j=2^t−1 a factor of 64 encodes bit t of the height and bits 2t and 2t+1 of its square. Within that factor the three columns use radix four, so adding two words produces no carry. Each height h needs slots only at 2^t≤h.

From a pair sum one can therefore read a+b and a²+b². Their values determine the unordered pair {a,b}, including a=b and zero. At coordinate j the two recovered heights determine how many offsets q must be added back to the two payloads. The old digit sums are recovered coordinate by coordinate. Consequently the original collision deletion tables apply to this recoding of the same surviving prime labels.

For height k≥1 the new capacity is 2^k·(∏q_j)·64^(1+⌊log₂k⌋). The calculation saves k−6(1+⌊log₂k⌋) binary digits. With the existing moduli and volume increments, the resulting bound at the next height has loss 3k+O(log k) over the observed log product. The coefficient 4 barrier applies to the former 2k overhead. Recovering the full result for the new single infinite set requires the encoding, cancellation, capacity and count transport lemmas.

SparseHeightTags.lean supplies the local decoder and unordered moment argument. The independent exact replay checks all 131,328 unordered height pairs below 512 and 49,770 word-pair sums of varied lengths, including 42,204 repeated sums.
