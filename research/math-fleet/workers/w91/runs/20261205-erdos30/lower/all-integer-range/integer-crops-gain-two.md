# Two marks above the integer square root on a finite interval

For every integer \(8\le m\le8192\), an integer Sidon set with \(m\) marks fits in \([1,(m-2)^2]\). Taking \(m=\lfloor\sqrt N\rfloor+2\) proves
\[
 h(N)\ \ge\ \lfloor\sqrt N\rfloor+2
 \qquad(36\le N\le67{,}092{,}480).
\]
The upper endpoint is \(8191^2-1\), so this verifies 67,092,445 consecutive integers.

The CSV records 8,183 actual arcs of the cyclic Bose trace-one Sidon lines. It uses the field rows and two-coordinate independent replay described in `integer-crops-8192.md`. The remaining orders are \(8\), witnessed by \(1,8,11,17,19,31,32,36\), and \(14\), witnessed by \(1,5,7,21,36,53,60,78,79,87,90,100,123,128\). For each explicit small ruler the verifier checks every unordered sum, including doubles. For the field crops it invokes the independent affine-coordinate replay, checks the improved width bound on every row, and checks that the union with the two directly verified sizes contains each integer from 8 through 8,192 exactly once.

```sh
python -B verify_interval_gain.py ./independent_integer_crops ../fifth-phases-65536.txt crops-gain-two-8192.csv
```

The command returned zero with empty standard error. The CSV has SHA-256 `025a690ef9ad9ba84eba0a9a7414bf2131062dd74af57229dd7a3581620f8ba1`. The JSON replay reports 1,072 independently reconstructed fields and 1,583 unit dilations. Its nested `field_replay` summary counts the field-only subset. The top-level interval includes both explicit integer rulers. The bound concerns the displayed finite range.
