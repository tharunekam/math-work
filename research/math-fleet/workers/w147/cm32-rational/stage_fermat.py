"""Stage the credited, immutable Fermat descent without importing admitted problem statements."""
from pathlib import Path
import hashlib
import sys


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def main():
    src, lic, definition_file, output = map(Path, sys.argv[1:])
    raw = src.read_bytes()
    assert git_blob(raw) == "c1484b0dc7cd016a6ca726ecab534a2845cbfb4d"
    formula = definition_file.read_text()
    start = formula.index("def congruentNumber (n : ℕ) : Prop :=")
    definition = formula[start:formula.index("\n\n", start)]
    assert definition.splitlines() == [
        "def congruentNumber (n : ℕ) : Prop :=",
        "  ∃ (a b c : ℚ), a ^ 2 + b ^ 2 = c ^ 2 ∧ n = (2⁻¹ : ℚ) * a * b"]
    text = raw.decode()
    old = "import FormalConjectures.Wikipedia.CongruentNumber"
    comparison = "example : type_of% CongruentNumber.not_congruentNumber_1 := not_congruentNumber_one"
    assert text.count(old) == text.count(comparison) == 1
    text = text.replace(old, "import Mathlib\n\nnamespace CongruentNumber\n" + definition + "\nend CongruentNumber\n")
    text = text.replace(comparison, "#print axioms CongruentNumberOneProof.not_congruentNumber_one")
    text = "/-\n" + lic.read_text().strip() + "\n-/\n" + text
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text)


if __name__ == "__main__":
    main()
