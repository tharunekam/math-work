"""Render a page with one kernel reduction for each integral row combination."""

def render_checked_page(name, rows, record):
    head='module\nprelude\npublic import CappedSparseRows\nimport all FourCoefficient\nimport all CappedSparseRows\n@[expose] public section\n'
    s=head+f'namespace Erdos132.CappedSparseRows.{name}\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n'
    names=[f'witness{i}' for i in range(len(rows))]
    for i,row in enumerate(rows):
        s+=f'def {names[i]} : Certificate := {record(row)}\nprivate theorem ok{i} : verify {names[i]} = true := by decide +kernel\n'
    s+='def certificates : Array Certificate := ['+', '.join(names)+'].toArray\n'
    s+='theorem checked : certificates.all verify = true := by\n  apply Array.all_eq_true_iff_forall_mem.mpr\n  intro z present\n'
    s+='  simp only [certificates,List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at present\n'
    s+='  rcases present with '+' | '.join('rfl' for _ in rows)+'\n'
    for i in range(len(rows)):s+=f'  · exact ok{i}\n'
    return s+f'end Erdos132.CappedSparseRows.{name}\n#print axioms Erdos132.CappedSparseRows.{name}.checked\n'


# These pages already have receipts for the original array reduction.
ORIGINAL_PAGES = {0, 1, 2, 4, 5, 6, 7, 11, 12, 22}


def render_selected_page(name, rows, legacy):
    if len(name) != 13 or not name.startswith("AxisWitness") or not name[-2:].isdigit():
        raise ValueError("unexpected residual witness page name")
    if not 1 <= len(rows) <= 8:
        raise ValueError("expected between one and eight residual witnesses")
    if int(name[-2:]) in ORIGINAL_PAGES:
        return legacy.render(name, rows)
    return render_checked_page(name, rows, legacy.record)
