# Exact directions at order twelve

All ordinary words use lexicographic triples. Each entry of a directed row is a decimal bit mask for its destinations. Primaries branch on conflicting opposed arcs and split independent destination families without overlap. The independent algorithm propagates domains of complete rows.

The full E133/H≤11 roster is the 5,054-word file Rcomputations/seventeen/signed-twelve/e133-h11.txt.gz (blob 94421101003c12a99a7b3471496abc91d707b497). Its ordinary census is pinned at ancestry tree 3177d66f6de02f3598e8afeb54154d47731f30c0, including the unrestricted-from-order-five prelude. Exact H=9 gives zero assignments under both methods. The earlier independent C receipt for all H≤8 is d324a93b8643dc525dfc9456429ae6f8a75eb902 in the same directory. Exact H=10 gives 1,694 ordinary words and 13,915 orientations.

The full E134 roster consists of 4,881 words in s12e134 from Rcomputations/uniform-sixteen/twelve-hole-order/zip12.json.gz (blob 2814cec37b74a42d83b161a43b0b570c1e2efc0d). Exact H=10 gives 48 ordinary words and 96 orientations.

Reproduce locally with Node.js from a checkout with both compressed inputs. Each run writes the complete positive word/direction JSON and prints the counts.

    node directions.js e133-h11.txt.gz 133 9 conflict h9-conflict.json
    node directions.js e133-h11.txt.gz 133 9 domain h9-domain.json
    node directions.js e133-h11.txt.gz 133 10 conflict e133-h10.json
    node directions.js zip12.json.gz 134 10 conflict e134-h10.json

The small-search bounds are exhaustive native computations. They are not Lean theorems for the original extremal problem.
