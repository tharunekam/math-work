"""Pack nonnegative integers into Lean lookup tables."""
def numeral(n):
    decimal = str(n)
    hexa = hex(n)
    return decimal if len(decimal) <= len(hexa) else hexa


def ar(name, entries):
    return f"def {name} : Array Nat := #[" + ",".join(map(numeral, entries)) + "]"


def grouped(values, chunk):
    for i in range(0, len(values), chunk):
        yield values[i:i + chunk]


def table(name, values, chunk):
    pages = list(grouped(values, chunk))
    lines = [ar(f"{name}{i}", page) for i, page in enumerate(pages)]

    def tree(lo, hi):
        if hi == lo + 1:
            return f"{name}{lo}"
        mid = (lo + hi) // 2
        return f"(if i < {mid * chunk} then {tree(lo, mid)} else {tree(mid, hi)})"

    lines.append(f"def {name}Read (i : Nat) := ({tree(0, len(pages))}).getD (i % {chunk}) 0")
    return lines

