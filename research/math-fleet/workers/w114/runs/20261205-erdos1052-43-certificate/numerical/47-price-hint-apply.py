"""Apply the optional W114 zero-row price hint to an isolated copy of the Lean source."""
import argparse
from pathlib import Path

def once(src, old, new):
    if src.count(old) != 1:
        raise ValueError("Expected exactly one source match: " + old)
    return src.replace(old, new)

def patchfiles(development, hint):
    names = ["ZeroThree", "CompactPrices", "DegreeCutoff", "Stream47"]
    files = {n: (development / (n+".lean")).read_text() for n in names}
    h = hint.read_text().split("namespace MathFleet.W114.ZeroThree",1)[1]
    files["ZeroThree"] += "\nnamespace MathFleet.W114.ZeroThree" + h
    ct = files["CompactPrices"]
    a = ct.index("private def priceLoop ")
    e = ct.index("/-- First candidate", a)
    part = ct[a:e]
    part = once(part, "private def priceLoop (xs", "private def priceLoop (classify : ℕ → Bool) (xs")
    part = once(part, "else if compositeTest g.q then", "else if classify g.q then")
    part = part.replace("priceLoop xs H target mode", "priceLoop classify xs H target mode")
    part = once(part, "def recoverPrices (xs", "def recoverPricesUsing (classify : ℕ → Bool) (xs")
    part += "abbrev recoverPrices := recoverPricesUsing compositeTest\n\n"
    files["CompactPrices"] = ct[:a] + part + ct[e:]
    deg = files["DegreeCutoff"]
    deg = once(deg, "private def eligible (q", "private def eligible (classify : ℕ → Bool) (q")
    deg = once(deg, "!ZeroThree.compositeTest q", "!classify q")
    deg = once(deg, "private def seek (H", "private def seek (classify : ℕ → Bool) (H")
    deg = once(deg, "if eligible q then", "if eligible classify q then")
    deg = deg.replace("seek H fuel", "seek classify H fuel")
    deg = once(deg, "def cutoffAfter (b", "def cutoffAfterUsing (classify : ℕ → Bool) (b")
    deg = once(deg, "seek H (128*", "seek classify H (128*")
    deg = once(deg, "end MathFleet.W114.Stream47", "abbrev cutoffAfter := cutoffAfterUsing ZeroThree.compositeTest\n\nend MathFleet.W114.Stream47")
    files["DegreeCutoff"] = deg
    st = files["Stream47"]
    st = once(st, "else cutoffAfter b c H (tag-2) xs",
               "else cutoffAfterUsing (if c=0 then priceHint47 else compositeTest) b c H (tag-2) xs")
    st = once(st, "(floor,recoverPrices xs z H scale mode)",
              "(floor,recoverPricesUsing priceHint47 xs z H scale mode)")
    files["Stream47"] = st
    return files

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("development", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--hint", type=Path, default=Path(__file__).with_name("47-price-hint.lean"))
    args = parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    for name, text in patchfiles(args.development,args.hint).items():
        (args.output/(name+".lean")).write_text(text)
