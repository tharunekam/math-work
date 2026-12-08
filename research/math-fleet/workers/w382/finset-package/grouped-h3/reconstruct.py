"""Rebuild the compact H3 witness from the registered original and its first numeric version."""
from hashlib import sha1, sha256
from pathlib import Path
import sys, re

def convert(first, text, grouped):
    assert sha256(first.encode()).hexdigest() == "865b1621ead27f25c8be70e2974ca2d41436668868375d30f50013f1ae33fbb2"
    assert sha256(text.encode()).hexdigest() == "8f63600e6dafe8ba561c45e843c59da5992ed19244562da552cbde1d17223de9"
    def tree(match):
        name, expression = match.groups()
        tokens = iter(re.findall(r"\.fork|\.value|\d+", expression))
        def parse():
            if next(tokens) == ".value":
                return int(next(tokens))
            return parse(), parse()
        root = parse()
        assert list(tokens) == []
        def describe(node):
            if isinstance(node, int):
                return [node], [node], 1
            left, lvalues, ldepth = describe(node[0])
            right, rvalues, rdepth = describe(node[1])
            return [None, *left, *right], lvalues + rvalues, 1 + max(ldepth, rdepth)
        def emit(node):
            if isinstance(node, int):
                return f"(.value {node})"
            preorder, leaves, depth = describe(node)
            if len(leaves) > 16:
                return f"(.fork {emit(node[0])} {emit(node[1])})"
            width = max(leaves).bit_length()
            bits = 0
            for v in reversed(preorder):
                bits = (bits << 1) if v is None else (bits << (width+1)) | (2*v+1)
            def read(fuel, bits):
                assert fuel > 0
                if bits % 2:
                    return (bits >> 1) % (1 << width), bits >> (width + 1)
                left, tail = read(fuel-1,bits >> 1)
                right, tail = read(fuel-1,tail)
                return (left,right),tail
            assert read(depth,bits) == (node,0)
            return f"(readChunk {width} {depth} {hex(bits)})"
        return f"private def {name} : Prefix := {emit(root)}"
    helper = "private def readChunk (width depth bits : Nat) : Prefix := (readPrefix width depth bits).1\n\n"
    for m in re.finditer(r"private def (geometry|weights) : Prefix := (.+)", first):
        n = m.group(1)
        replacement = (helper if n=="geometry" else "") + tree(m)
        text, count = re.subn(r"private def "+n+r" : Prefix := [^\n]+",lambda _: replacement,text)
        assert count == 1
    where = text.index("def allowed ")
    membership = """private def hasPoint (xs : List Nat) (i : Nat) : Bool := xs.any (· == i)

@[simp] private theorem hasPoint_iff {xs : List Nat} {i : Nat} : hasPoint xs i = true ↔ i ∈ xs := by
  simp [hasPoint]

"""
    text = text[:where] + membership + text[where:]
    for xs in ["prior","yes","no","(points r)"]:
        text=text.replace(xs+".contains ","hasPoint "+xs+" ")
    text="\n".join(line if "admissible, Bool.and_eq_true" in line else line.replace("List.contains_iff_mem","hasPoint_iff") for line in text.split("\n"))
    assert sha256(text.encode()).hexdigest() == "ad9c75770ec9a9061ba8bd0cf2135adfe250aa485f362c9493b2db64026ec880"
    if grouped:
        helpers="""private theorem consFamily {r : Nat × AffineCover.Certificate} {rs : List (Nat × AffineCover.Certificate)}
    (ok : accepts r = true) (tail : Family rs) : Family (r :: rs) := by
  intro x hx
  rcases List.mem_cons.mp hx with eq | rest
  · subst x
    exact accepted (w := r.1) (t := r.2) ok
  · exact tail x rest

private theorem nilFamily : Family [] := by intro r h; cases h

"""
        text=text.replace("  all_goals apply family_of_check\n  all_goals decide +kernel","  all_goals repeat' apply consFamily\n  all_goals first | exact nilFamily | decide +kernel")
        text=text.replace("theorem join {xs ys",helpers+"theorem join {xs ys",1)
        assert sha256(text.encode()).hexdigest() == "efae68b0345e0f22c1ebc68d5c70055227e9136fd31d8f38756708d326d64d8e"
    return text

if __name__ == '__main__':
    first, numeric, output, mode = sys.argv[1:]
    result = convert(Path(first).read_text(),Path(numeric).read_text(),mode=="grouped")
    Path(output).write_text(result,encoding="utf-8",newline="\n")
