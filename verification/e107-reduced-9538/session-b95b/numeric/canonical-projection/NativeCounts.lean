import CanonicalNumeric

/-! Native diagnostics only. -/
def main : IO Unit := do
  IO.println s!"quad_rows={OMA.E107ReachCNF.quadRowCountView}"
  IO.println s!"chain_rows={OMA.E107ReachCNF.chainRowCountView}"
  IO.println s!"five_rows={OMA.E107ReachCNF.fiveRowCountView}"
  IO.println s!"all_rows={OMA.E107ReachCNF.rowCountView}"
