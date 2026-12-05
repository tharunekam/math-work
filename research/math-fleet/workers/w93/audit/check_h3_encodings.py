"""Cross-check the two w93 encoders against H3 and 16 vertex-deletion models.

Run with Python 3.10+ from any directory. No extra packages or solver are needed.
The target is H3 in lefttosolve2/open-math-agents, reductions/
Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean,
SHA-256 90fbdc146e2c96f21d2bd79f11916b2c79a085a07a2c84e549a80d4413792706.

Model bit j is the color of the j-th lexicographically ordered retained triple,
with j starting at zero. Z3 found the models using independent clauses for every
choice of two opposed chains on six distinct vertices. All checks below use
the certificate bits directly, including pairs with shared interior vertices.
"""

from functools import reduce
from itertools import combinations, product
from operator import and_
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import counterexample
import geometric_cnf

FIXED = {(6, 7, 8): True, (7, 8, 9): False, (6, 7, 9): True,
         (6, 8, 9): True, (3, 4, 5): False, (10, 11, 12): False,
         (7, 9, 10): True}

# Different deletions can share a model after the retained labels are compressed.
HEX_MODELS = (
    "65b06000c00580000c306402dfbf80000c33f820b66befdfdf8fe96cd7dfbfbf1fd0005b35b7efedc7f40000080000c30f8207d000002003",
    "65b06000d80d80000c106c06dfbf96cd6dbbfb7036036c9fc100006c06dbbfb70006f61b01b64fe48001bd92106c06d93f92000656484cad",
    "65b06000c00d80000c316c07dfbf96cd6dbbfb60b6036ddfdb00000000c33f820000425b21b6efe8840110bfb96cd6dbbfb61a06c2feedce",
    "6090244fffffffffffc0ffffc0007ffffc00070c36ffe000086037fffff80078fc7f9efffff0001c301be78043ffffc00070c06f9e010035",
    "6180205000210645fff82057df8006457df963e41229efcb0f200020109f8004400002080423e0011000009f7800108780044000021de1de",
    "61906000480582452ff82402df8002402cf801f4000060800120902000c100024127fe0910b240049249ff9ff02442c900124923fe7fc7fc",
    "5b82600040016ef7df96ef7df8016ee7dfb8384b773efdc1c20002607df80004000025bb9f7ee0e100000be78020047800040000209e006",
    "1658020100020161ffff9601fff847fffffffc7e400084fc20200002013cf84064003ee000423e1010000fb801000108784040001ee0043dd",
    "1658020100020160ffff960f7df8416cd7dfb434400084fc00000016cd7dfb4344007ee0804f3e1011000fb801000108780000001ee004005",
    "1bcf07d99681207d99dffb001002803409037806ffeccefbc037fbd3001002802fc2a008000400a003f0a8020fd80010028007c2a008176176",
)
MODEL_FOR_DELETION = (0, 0, 0, 1, 2, 1, 3, 4, 5, 4, 6, 7, 8, 9, 9, 9)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def packet(bits):
    a, b, c, d = bits
    return a == b == c or (a == b and c == d) or b == c == d


def no_aba(bits):
    return all(a == b or b == c for a, b, c in combinations(bits, 3))


def consecutive(vertices):
    return zip(vertices, vertices[1:], vertices[2:])


def packet_truth_table():
    allowed = 0
    for bits in product((False, True), repeat=4):
        legal = packet(bits)
        check(legal == no_aba(bits), f"packet mismatch at {bits}")
        allowed += legal
        for slot, triple in enumerate(combinations(range(4), 3)):
            for banned in (False, True):
                lits = tuple((bits[j] != banned) if k != 1 else
                             (bits[j] == banned) for k, j in enumerate(triple))
                falsified = tuple(bits[j] for j in triple) == (banned, not banned, banned)
                check(any(lits) != falsified, f"packet literal polarity {slot} {banned}")
    check(allowed == 8, "packet truth table cardinality")
    return allowed


def exhaustive_six():
    """One integer bit for each coloring of the twenty triples on six vertices."""
    vertices = tuple(range(6))
    triples = list(combinations(vertices, 3))
    size = 1 << len(triples)
    full = (1 << size) - 1
    colors = {}
    for index, triple in enumerate(triples):
        if index < 3:
            pattern = bytes(((0xAA, 0xCC, 0xF0)[index],))
        else:
            half_bytes = 1 << (index - 3)
            pattern = bytes(half_bytes) + bytes([255]) * half_bytes
        colors[triple] = int.from_bytes(pattern * (size // 8 // len(pattern)), "little")

    def intersection(masks):
        return reduce(and_, masks, full)

    def mono_mask(points, sign, iterator):
        return intersection(colors[t] if sign else full ^ colors[t] for t in iterator(points))

    legal = full
    for quad in combinations(vertices, 4):
        a, b, c, d = (colors[t] for t in combinations(quad, 3))
        ab, bc, cd = (full ^ x for x in (a ^ b, b ^ c, c ^ d))
        direct = (ab & bc) | (ab & cd) | (bc & cd)
        compact = intersection(full ^ ((x ^ y) & (y ^ z))
                               for x, y, z in combinations((a, b, c, d), 3))
        check(direct == compact, f"six-point packet {quad}")
        legal &= direct

    for size_in_points in (3, 4, 5, 6):
        for points in combinations(vertices, size_in_points):
            for sign in (False, True):
                literal = mono_mask(points, sign, lambda p: combinations(p, 3))
                chain = mono_mask(points, sign, consecutive)
                check(legal & (literal ^ chain) == 0, f"chain extension {points} {sign}")

    some_joined = 0
    for left_size, right_size in ((4, 4), (5, 3)):
        all_pairs = disjoint_pairs = 0
        for left in combinations(vertices, left_size):
            for right in combinations(vertices, right_size):
                if (left[0], left[-1]) != (right[0], right[-1]):
                    continue
                pair = mono_mask(left, False, consecutive) & mono_mask(right, True, consecutive)
                all_pairs |= pair
                if set(left[1:-1]).isdisjoint(right[1:-1]):
                    disjoint_pairs |= pair
        some_joined |= all_pairs
        check(legal & (all_pairs ^ disjoint_pairs) == 0,
              f"disjoint interiors {left_size}, {right_size}")
    def some_mono(n, sign):
        return reduce(int.__or__, (mono_mask(s, sign, lambda p: combinations(p, 3))
                                   for s in combinations(vertices, n)), 0)

    reference = legal & ~(some_mono(5, True) | some_mono(6, False) | some_joined)
    original = (counterexample.VERTICES, counterexample.FIXED,
                geometric_cnf.VERTICES, geometric_cnf.FIXED)
    try:
        counterexample.VERTICES = geometric_cnf.VERTICES = vertices
        counterexample.FIXED = {}
        geometric_cnf.FIXED = ()
        values = {i: colors[t] for i, t in enumerate(triples, 1)}
        for require_false_five in (True, False):
            nvars, rows = counterexample.counterexample(require_false_five)
            expected = reference & some_mono(5, False) if require_false_five else reference
            check(project_cnf(nvars, rows, values, full) == expected,
                  f"six-point direct encoder, witness={require_false_five}")
        names, keyed = geometric_cnf.instance()
        check(project_cnf(len(names), [row for _, row in keyed], values, full) == reference,
              "six-point geometric encoder")
    finally:
        (counterexample.VERTICES, counterexample.FIXED,
         geometric_cnf.VERTICES, geometric_cnf.FIXED) = original
    return size, legal.bit_count()


def project_cnf(nvars, rows, colors, full):
    """Eliminate each encoder's auxiliaries simultaneously for every color assignment.

    A mixed clause forces its single auxiliary when all color literals are false.
    Witnesses in the positive existence clause may all take their maximum values.
    Endpoints in negative exclusion clauses may all take their minimum values.
    Variables from those two families must never share a pure clause across signs.
    """
    first_aux = len(colors) + 1
    low = dict.fromkeys(range(first_aux, nvars + 1), 0)
    forbidden = low.copy()
    maximize, minimize = set(), set()

    def truth(lit, assignment):
        bits = assignment[abs(lit)]
        return bits if lit > 0 else full ^ bits

    for row in rows:
        aux = [lit for lit in row if abs(lit) >= first_aux]
        colored = [lit for lit in row if abs(lit) < first_aux]
        if aux and colored:
            check(len(aux) == 1, "unexpected mixed clause")
            color_union = reduce(int.__or__, (truth(lit, colors) for lit in colored), 0)
            forced = full ^ color_union
            lit = aux[0]
            (low if lit > 0 else forbidden)[abs(lit)] |= forced
        elif aux:
            if all(lit > 0 for lit in aux):
                maximize.update(aux)
            else:
                check(all(lit < 0 for lit in aux), "mixed polarity in auxiliary clause")
                minimize.update(-lit for lit in aux)
    check(maximize.isdisjoint(minimize), "overlapping auxiliary families")

    augmented = dict(colors)
    for var in low:
        augmented[var] = full ^ forbidden[var] if var in maximize else low[var]
    valid = full
    for row in rows:
        valid &= reduce(int.__or__, (truth(lit, augmented) for lit in row), 0)
    return valid


def check_source_model(colors, fixed):
    vertices = range(15)
    for quad in combinations(vertices, 4):
        bits = tuple(colors[t] for t in combinations(quad, 3))
        check(packet(bits) and no_aba(bits), f"illegal source packet {quad}")
    check(all(colors[t] == b for t, b in fixed.items()), "retained units")

    def monochromatic(points, sign):
        return all(colors[t] == sign for t in combinations(points, 3))

    false_fives = sum(monochromatic(s, False) for s in combinations(vertices, 5))
    check(false_fives > 0, "missing positive false-five hypothesis")
    check(not any(monochromatic(s, True) for s in combinations(vertices, 5)), "true five")
    check(not any(monochromatic(s, False) for s in combinations(vertices, 6)), "false six")
    for left_size, right_size in ((4, 4), (5, 3)):
        def endpoints(n, sign):
            return {(s[0], s[-1]) for s in combinations(vertices, n)
                    if all(colors[t] == sign for t in consecutive(s))}
        check(endpoints(left_size, False).isdisjoint(endpoints(right_size, True)),
              f"joined endpoints {left_size}, {right_size}")
    return false_fives


def extend_and_check(clauses, values):
    """Extend given colors by unit/pure literals and check every original row."""
    values = values.copy()
    pending = clauses
    while pending:
        residual = []
        units = set()
        signs = set()
        for row in pending:
            if any(abs(lit) in values and values[abs(lit)] == (lit > 0) for lit in row):
                continue
            left = [lit for lit in row if abs(lit) not in values]
            check(left, f"false CNF row {row}")
            residual.append(left)
            signs.update(left)
            if len(left) == 1:
                units.add(left[0])
        if not residual:
            break
        chosen = units or {lit for lit in signs if -lit not in signs}
        check(chosen and all(-lit not in chosen for lit in chosen),
              "unit/pure-literal extension did not resolve CNF")
        values.update((abs(lit), lit > 0) for lit in chosen)
        pending = residual
    check(all(any(values.get(abs(lit), False) == (lit > 0) for lit in row) for row in clauses),
          "invalid complete assignment")


def audit_deletions():
    check(dict((row[:3], row[3]) for row in geometric_cnf.FIXED) == FIXED,
          "geometric encoder signed units drifted")
    check(counterexample.FIXED == FIXED, "direct encoder signed units drifted")
    for deleted, index in enumerate(MODEL_FOR_DELETION):
        retained = [a for a in range(16) if a != deleted]
        renumber = dict(zip(retained, range(15)))
        fixed = {tuple(renumber[a] for a in t): b for t, b in FIXED.items() if deleted not in t}
        mask = int(HEX_MODELS[index], 16)
        triples = list(combinations(range(15), 3))
        check(mask.bit_length() <= len(triples), "oversized model")
        colors = {t: bool((mask >> i) & 1) for i, t in enumerate(triples)}
        false_fives = check_source_model(colors, fixed)

        # Rebuild the actual two encoders on the increasing image of this deletion.
        counterexample.VERTICES = geometric_cnf.VERTICES = tuple(range(15))
        counterexample.FIXED = fixed
        geometric_cnf.FIXED = [(*t, b) for t, b in fixed.items()]
        values = {i: colors[t] for i, t in enumerate(triples, 1)}
        for require_false_five in (True, False):
            _, rows = counterexample.counterexample(require_false_five)
            extend_and_check(rows, values)
        names, keyed = geometric_cnf.instance()
        geometric_values = {i: colors[key[1:]] for i, key in enumerate(names, 1)
                            if key[0] == "color"}
        extend_and_check([row for _, row in keyed], geometric_values)
        print(f"delete {deleted:2}: direct (both variants) and geometric SAT;"
              f" {false_fives} monochromatic false five-sets")


if __name__ == "__main__":
    print(f"packet: {packet_truth_table()} of 16 patterns")
    total, legal = exhaustive_six()
    print(f"six vertices: {total} colorings, {legal} legal packet signatures")
    audit_deletions()
