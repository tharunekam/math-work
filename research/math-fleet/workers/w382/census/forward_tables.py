"""Generate cached geometric rules and balanced interval-capacity lookups."""

def lookup(variable, entries, first=0):
    if len(entries) == 1:
        return entries[0]
    middle = len(entries) // 2
    left = lookup(variable, entries[:middle], first)
    right = lookup(variable, entries[middle:], first+middle)
    if left == right:
        return left
    return f"(if {variable} < {first+middle} then {left} else {right})"


def render_tables(width, capacities):
    lines = []
    table = []
    for third in range(width):
        rows = []
        for step in range(1, min(third//2, width-third-1)+1):
            start = third-2*step
            required = (1<<start) | (1<<(start+step)) | (1<<third)
            excluded = 1<<(third+step)
            rows.append(
                f"(ForwardCapped.Rule.forward {width} {start} {step} "
                f"(by decide +kernel) (by decide +kernel)).cached "
                f"{required} {excluded} (by decide +kernel)"
            )
        if rows:
            name = f"rows{third:02}"
            lines += [f"private def {name} : List (ForwardCapped.Rule {width}) :=",
                      "  [" + ",\n   ".join(rows) + "]", ""]
            table.append(name)
        else:
            table.append("[]")
    lines += [
        f"def rows (point : Nat) : List (ForwardCapped.Rule {width}) :=",
        f"  if point < {width} then {lookup('point', table)} else []", "",
        "def fastCap (length : Nat) : Nat :=",
        f"  if length < {width} then {lookup('length', list(map(str, capacities[:width])))} else length", "",
        "private theorem fastCap_values :",
        f"    (List.range {width}).all (fun length =>",
        f"      decide (fastCap length = Capped.bound {capacities[:width]} length)) = true := by",
        "  decide +kernel", "",
        f"theorem fastCap_eq (length : Nat) : fastCap length = Capped.bound {capacities[:width]} length := by",
        f"  by_cases inside : length < {width}",
        "  · exact of_decide_eq_true (List.all_eq_true.mp fastCap_values length (List.mem_range.mpr inside))",
        "  · simp [fastCap, Capped.bound, inside]", "",
    ]
    return lines
