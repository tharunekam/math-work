"""Adapt the exact event solver to 362-wide strip releases without changing its search rules."""
from pathlib import Path
import sys

def applied(text, old, new):
    if text.count(old) != 1:
        raise ValueError("original event solver differs at " + old)
    return text.replace(old, new)

def prepare(text):
    for old,new in (
            ("max_cut_width = 256", "max_cut_width = 512"),
            ("std::array<std::uint16_t,64>", "std::array<std::uint32_t,64>"),
            ("static_cast<std::uint16_t>(((t-row)<<8)|freed[t])",
             "((static_cast<std::uint32_t>(t-row)<<16)|static_cast<std::uint32_t>(freed[t]))"),
            ("memo && row>0 && side<256", "memo && row>0 && side<=max_cut_width")):
        text = applied(text,old,new)
    return text

if __name__ == "__main__":
    Path(sys.argv[2]).write_text(prepare(Path(sys.argv[1]).read_text()))
