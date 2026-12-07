"""Screen each bottom row separately; every budget-limited row is retained."""
from pathlib import Path
import sys


def replace_once(s, old, new):
    if s.count(old) != 1:
        raise ValueError("unexpected solver revision")
    return s.replace(old, new)


def prepare(s, cap):
    if cap < 1:
        raise ValueError("each row must receive a positive search budget")
    s = replace_once(s, "long long limit, visits = 0", "long long possible_rows = 0, limit, visits = 0")
    s = replace_once(s, "            if (can_continue && sweep(next,unused^chosen)) return true;", """
            long long total_limit = limit;
            bool capped = row == 0 && limit - visits > ROOTCAP;
            if (capped) limit = visits + ROOTCAP;
            bool witness = can_continue && sweep(next,unused^chosen);
            limit = total_limit;
            if (witness) return true;
            if (capped && reached_limit) {
                reached_limit=false;
                ++possible_rows;
                std::cout<<"retain "<<std::hex<<chosen<<" "<<choice.flipped<<std::dec<<"\\n";
            }""".replace("ROOTCAP", str(cap)))
    s = replace_once(s, 's.reached_limit?"partial":"excluded"', 's.reached_limit?"partial":s.possible_rows?"screened":"excluded"')
    return s


if __name__ == "__main__":
    src, out, cap = sys.argv[1:]
    Path(out).write_text(prepare(Path(src).read_text(), int(cap)))
