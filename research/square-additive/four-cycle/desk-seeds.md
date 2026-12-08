# Two independent five-column configurations

The public notes for [MSE-3099983](https://lefttosolve.com/p/mse-3099983) identify two five-by-four rectangles outside the 454 affine-square classes in our Urpala–Egense transposition registry. For both rectangles the eight-prime four-cycle search recovers all four known rows. No further rational row appears in any of the 15 tested four-cycle conditions. The supplied reconstruction checks the square at each of the five columns exactly.

| Source | Integer column roots after normalization | Primitive unsigned ratios | Nonzero signed square tests |
|---|---|---:|---:|
| Incrediblez7, entries #912283 and #912449; subsequent analysis by xiaochuansun114514-sudo | 0, 3952, 8075, 15872, 22176 | 30,667,648 | 880 |
| sunidhiashtekar, desk note dated December 8, 2026 at 01:47 UTC | 51612, 75900, 58420, 115863, 508530 | 674,065,280 | 1,070 |

The first row parameter is itself a rational square, because one column is zero. The four known nonnegative square roots are 0, 12540, 255360/43 and 337280/33. A new one would require at least nine effective prime factors in its reduced denominator q. If q is odd then q≥3·5·7·11·13·17·19·23·29=3,234,846,615. If q has exactly one factor of two, the corresponding lower bound doubles. If 4 divides q then q≥4·3·5·7·11·13·17·19·23=446,185,740. The earlier desk notes report much larger numerical lower bounds for three individual branches from companion PARI/GP Mordell–Weil calculations. The new exclusion controls the number of distinct prime factors without any height cutoff. The cutoff applies to the normalized columns in the second example; its conversion back to the original rational labels is in desk-seeds.json.

    g++ -std=c++17 -O3 -Wall -Wextra -Werror wide_ratios.cpp -lgmpxx -lgmp -o wide-ratios
    python3 cycle_ratios.py --seeds desk-seeds.json --table 1 --engine ./wide-ratios --output incredible-four-legs.json
    python3 cycle_ratios.py --seeds desk-seeds.json --table 2 --engine ./wide-ratios --output sunidhi-five-labels.json
