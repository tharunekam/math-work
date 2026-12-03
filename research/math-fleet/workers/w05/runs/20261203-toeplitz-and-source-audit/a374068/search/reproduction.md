# Reproduction and file inventory

Run the commands in [results.md](results.md) from this directory. The four C++ sources require C++20, a compiler supporting unsigned 128-bit integers, and GMP with its C++ bindings (gmpxx.h, libgmpxx, libgmp). The inner permanent loop uses fixed-width limbs; GMP arbitrarily large integers handle the width bound and comparisons. The three auxiliary C++ programs include search.cpp and need that file beside them.

The numeric verifier, exchange diagnostic and gap-polynomial proof use only Python 3’s standard library. The optional coupling diagnostic requires NumPy and SciPy (including scipy.sparse.csgraph.maximum_flow). It imports gap_coefficients.py. No program requires SymPy.

Additional reproduction commands for [structural.md](structural.md) and its diagnostics are:

~~~
python gap_coefficients.py 3 4 5 6
python gap_coefficients.py 7
python coupling.py
g++ -std=c++20 -O3 -march=native structured.cpp -lgmpxx -lgmp -o structured
./structured 11 18
~~~

The first-prime global inequality remains unproved.

The file SHA256SUMS lists the exact archive allowlist and digests for the three reviewed-scope Markdown files, the C++ and Python source files, and every result log. To check the copied files, run:

~~~
sha256sum -c SHA256SUMS
~~~

The manifest itself travels alongside its listed files. Executables and Python bytecode are reproducible build outputs and are excluded.
