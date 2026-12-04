# Reproducing the search2 results from source

Run from the directory containing this file. The directory layout matters
because Python imports companion modules and the later certificates read
earlier receipts by filename. The main results need a C++17 compiler,
Python 3.9 or newer, and SymPy for the determinant and fixed-slope runs.
The unrestricted-box and all-length denominator-six checks use only the
Python standard library and their C++ executables. A compiler supporting
unsigned 128-bit integers is used by interval_divisors.cpp.

The authoritative claims and their mathematical inputs are in
UNRESTRICTED_BOX.md, DENOMINATOR_SIX.md, DENOMINATOR_SEVEN.md,
DENOMINATOR_NINE.md, SCALE_WINDOW.md and FIXED_SLOPES.md.
INTEGER_CENTER_SLOPES.md gives a separate proof for integral center
ratios. FROZEN_MANIFEST.json lists the source and receipt hashes of the
snapshot. C++ executables can be regenerated locally; timestamps,
elapsed times and executable hashes may differ across environments.

## Unrestricted original-statement box and the resulting global inequalities

~~~sh
c++ -std=c++17 -O3 unrestricted_box.cpp -o /tmp/jsp677_unrestricted_box
c++ -std=c++17 -O3 unrestricted_fingerprint.cpp -o /tmp/jsp677_unrestricted_fingerprint
python unrestricted_certificate.py --powers /tmp/jsp677_unrestricted_box \
  --fingerprint /tmp/jsp677_unrestricted_fingerprint --out unrestricted-all-lengths.json
~~~

## All lengths with reduced center denominator through six

~~~sh
c++ -std=c++17 -O3 small_denominator_box.cpp -o /tmp/jsp677_small_denominator_box
python denominator_six_certificate.py --binary /tmp/jsp677_small_denominator_box \
  --out q6-all-lengths.json
python integer_slope_controls_v2.py > integer-slope-controls-v2.json
~~~

## The complete low-length and high-length finite-denominator checks

The three determinant receipts use every necessary coefficient ratio.
The fixed-slope receipts for lengths 26–100 cover the two slope ranges
on either side of 2. Both common-scale ranges are unlimited.

~~~sh
Q60=1000000000000000000000000000000000000000000000000000000000000
python complete_directions_v3.py --lengths 5 --qmax "$Q60" --sample 0 \
  --digits 145 --out k5-all-q60.json
python complete_directions_v3.py --lengths 6-22 --qmax "$Q60" --sample 0 \
  --digits 145 --out k6-22-all-q60.json
python complete_directions_v3.py --lengths 23-25 --qmax "$Q60" --sample 0 \
  --digits 145 --out k23-25-all-q60.json
python verify_v3.py > controls.json
c++ -std=c++17 -O3 interval_divisors.cpp -o /tmp/jsp677_interval_divisors
python fixed_slope_v1.py --kmin 26 --kmax 100 --qmax 12 --all-below-q 2 \
  --out k26-100-slopes.json
python small_slopes_mitm.py --kmin 26 --kmax 100 --qmax 12 \
  --binary /tmp/jsp677_interval_divisors --out k26-100-q12-complement.json
python verify_fixed_slopes.py --binary /tmp/jsp677_interval_divisors > fixed-slope-controls.json
~~~

Optional comparisons retained separately are the sampled ratios of lengths
25–100 (conditional on each sampled ratio), and the old length-five comparison.
The old comparison alone requires the earlier audit files
../a/k5_coverage_check.py and ../a/validate677.py. No main search2 theorem
requires the prior Worley implementation.

~~~sh
python complete_directions_v3.py --lengths 25-100 \
  --qmax 1000000000000000000000000000000 --sample 12 --digits 90 \
  --out k25-100-s12-q30.json
python crosscheck_k5.py > crosscheck-k5.json
~~~

## All lengths with reduced center denominators seven, eight and nine

Use the receipts above at their stated filenames. The certifiers verify
their ranges and record their hashes, then independently check the additional
large-length regions and the small lengths below five.

~~~sh
c++ -std=c++17 -O3 denominator_seven_gaps.cpp -o /tmp/jsp677_seven_gaps
python denominator_seven_certificate.py --binary /tmp/jsp677_seven_gaps \
  --out q7-all-lengths.json
c++ -std=c++17 -O3 rational_slope_gaps_v2.cpp -o /tmp/jsp677_rational_gaps
python center_ratio_bound.py > center-ratio-bound.json
python denominator_nine_certificate.py --binary /tmp/jsp677_rational_gaps \
  --out q9-all-lengths.json
~~~
