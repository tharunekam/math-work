"""Render exact W02 guards and signed one-based RUP hints as kernel computations."""
import argparse
import json
from pathlib import Path


def literal(signed):
    return f"({abs(signed)-1}, {'true' if signed > 0 else 'false'})"


def lean_list(elements):
    return "[" + ", ".join(elements) + "]"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("proofs", type=Path, nargs="+")
    args = parser.parse_args()
    print("import ResidualCases\n\nnamespace Green17Bridge.Frozen\n")
    print("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n")
    for file in args.proofs:
        row = json.loads(file.read_bytes())
        k = row["ledger_index"]
        print(f"def cube{k} : List (Literal Nat) :=\n  {lean_list(map(literal, row['cube']))}\n")
        steps = ["(" + lean_list(map(literal, c)) + ", " + lean_list(map(str, hs)) + ")" for c, hs in row["steps"]]
        print(f"def trace{k} : List RUP.Step :=\n  [" + ",\n   ".join(steps) + "]\n")
        print(f"theorem replay{k} : RUP.replay (restrictCube counterexampleCNF cube{k}).clauses trace{k} = true := by\n  decide +kernel\n")
        print(f"theorem excludes{k} (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)\n    (hg : MatchesCube f cube{k}) : False :=\n  exclude_verified_cube _ _ _ replay{k} f hs hg\n")
        print(f"#print axioms excludes{k}\n")
    print("end Green17Bridge.Frozen")


if __name__ == "__main__":
    main()
