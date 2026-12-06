"""Use the same certified capacities for the 45-site front and the true 90-site continuation."""
from forward_tables import render_tables


def emit_scores(base, caps, emit, core="DensePopulation"):
    right=render_tables(90,list(range(90)))
    right=right[:next(i for i,line in enumerate(right) if line.startswith("def fastCap "))]
    emit(base,[core,"ForwardCap44","MaskCapacity20Complete"],[
        "namespace Front",*render_tables(45,caps),"end Front","namespace Back",*right,"end Back",
        "abbrev cap20 := FourTermInterval.MaskCapacity.Table20.cap",
        "def shortScore (j n m : Nat) : Nat := min (Front.fastCap n)",
        "  (min (tileScore cap20 false j n m) (tileScore cap20 true j n m))",
        "def backScore (j n m : Nat) : Nat := min (Front.fastCap n)",
        "  (min (longScore cap20 false j n m) (longScore cap20 true j n m))",
        "private theorem ordinary {width : Nat} : ValidScore width (fun _ n _ => Front.fastCap n) := by",
        "  simpa only [Front.fastCap_eq] using (capacity_valid (width := width) ForwardCap44.all)",
        "theorem short_valid : ValidScore 45 shortScore := by",
        "  have o := FourTermInterval.MaskCapacity.Table20.upper",
        "  exact min_valid ordinary (min_valid (tileScore_valid o false) (tileScore_valid o true))",
        "theorem back_valid : ValidScore 90 backScore := by",
        "  have o := FourTermInterval.MaskCapacity.Table20.upper",
        "  exact min_valid ordinary (min_valid (longScore_valid o false) (longScore_valid o true))"])
