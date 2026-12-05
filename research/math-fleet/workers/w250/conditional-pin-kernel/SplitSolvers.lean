namespace W250Bridge

theorem joinOnOrientation (pins : List W40Rules.Unit) (a b c : W40Coloring.Point)
    (whenFalse : ∀ g : W40Coloring.Coloring, W40Coloring.Packet g →
      W40Rules.UnitsHold g (pins ++ [((a,b,c),false)]) → W40Coloring.Outcome g)
    (whenTrue : ∀ g : W40Coloring.Coloring, W40Coloring.Packet g →
      W40Rules.UnitsHold g (pins ++ [((a,b,c),true)]) → W40Coloring.Outcome g) :
    ∀ g : W40Coloring.Coloring, W40Coloring.Packet g →
      W40Rules.UnitsHold g pins → W40Coloring.Outcome g := by
  intro g hp known
  have single : W40Rules.UnitsHold g [((a,b,c),g a b c)] := by
    intro u hu
    have eq : u = ((a,b,c),g a b c) := List.mem_singleton.mp hu
    subst u
    rfl
  have extend := appendUnits_hold known single
  cases e : g a b c with
  | false => exact whenFalse g hp (e ▸ extend)
  | true => exact whenTrue g hp (e ▸ extend)

end W250Bridge
