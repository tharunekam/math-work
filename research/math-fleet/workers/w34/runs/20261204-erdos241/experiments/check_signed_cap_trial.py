"""Check coarse rational coefficient and variation estimates for the signed-cap witness.

Usage: python check_signed_cap_trial.py [path/to/paper.html | coefficients.json]
The JSON input is the 101 strings in Appendix A's a_p column in index order.
"""
from fractions import Fraction as F
from hashlib import sha256
from html.parser import HTMLParser
import json
from math import comb
from pathlib import Path
import re
import sys
from urllib.request import urlopen

SOURCE = "https://arxiv.org/html/2602.07292v1"


class TableParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.rows = []
        self.row = None
        self.cell = None

    def handle_starttag(self, tag, attrs):
        if tag == "tr":
            self.row = []
        if tag in {"td", "th"} and self.row is not None:
            self.cell = []

    def handle_data(self, data):
        if self.cell is not None:
            self.cell.append(data)

    def handle_endtag(self, tag):
        if tag in {"td", "th"} and self.cell is not None:
            self.row.append("".join(self.cell).strip().replace("−", "-"))
            self.cell = None
        if tag == "tr" and self.row is not None:
            self.rows.append(self.row)
            self.row = None


def coefficients(text):
    if text.lstrip().startswith("["):
        return json.loads(text)
    parser = TableParser()
    parser.feed(text)
    for start, row in enumerate(parser.rows):
        if len(row) != 2 or row[0] != "0":
            continue
        section = parser.rows[start:start + 101]
        if len(section) != 101:
            continue
        if all(len(item) == 2 and item[0] == str(j) and
               re.fullmatch(r"-?0\.\d{128}", item[1]) for j, item in enumerate(section)):
            return [item[1] for item in section]
    raise ValueError("Appendix A a_0 through a_100 were not found")


def main():
    text = Path(sys.argv[1]).read_text() if len(sys.argv) > 1 else urlopen(SOURCE).read().decode()
    v = coefficients(text)
    assert len(v) == 101 and all(re.fullmatch(r"-?0\.\d{128}", x) for x in v)
    a = [F(x) for x in v]
    err = F(1, 10**128)
    w = [F(4**j, comb(2*j, j)) for j in range(101)]
    assert all(q <= 2*j + 1 for j, q in enumerate(w))
    d = [q * x for q, x in zip(w, a)]
    assert F(98, 100) < a[0] - err and a[0] + err < 1
    assert sum(w[j] * (abs(a[j]) + err) for j in range(1, 101)) < F(33, 1000)
    assert sum(j*w[j] * (abs(a[j]) + err) for j in range(1, 101)) < F(37, 1000)
    m = sum(a)
    assert abs(m-1) <= 101*err
    normalized_error = sum(w[j]*(err+abs(a[j]/m - a[j])) for j in range(101))
    assert normalized_error < F(2, 10**124)
    delta, L = F(1, 10**39), 40000
    gain = (1-F(11,2*L))*delta**3/(4*L**2)
    assert gain > F(15, 10**128) > F(1, 10**127)
    signed_budget = (1+F(3, 10**124))**3 * (1 + delta + F(1, 10**127))
    assert signed_budget < 1 + F(101, 10**41)
    print(json.dumps({
        "source": SOURCE, "section": "Appendix A, a_0 through a_100",
        "sha256_of_csv_of_exact_display_decimals": sha256(",".join(v).encode()).hexdigest(),
        "coefficient_count": len(v), "decimal_places_per_coefficient": 128,
        "rounded_coefficient_sum_minus_one": str(m-1),
        "sum_nonconstant_absolute_P_coefficients_upper": "33/1000",
        "sum_j_times_absolute_P_coefficients_upper": "37/1000",
        "normalized_rounded_P_error_less_than": "2e-124",
        "contradiction_energy_drop_greater_than": "1.5e-127",
        "published_primal_minus_dual_gap_less_than": "1e-127",
        "explicit_trial_signed_cap_minus_optimum_less_than": "1.01e-39",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
