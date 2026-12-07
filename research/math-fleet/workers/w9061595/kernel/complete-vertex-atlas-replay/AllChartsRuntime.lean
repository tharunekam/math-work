import StarBatch
import StarProbeColumns

open E19Star E19Star.Data

def main (_ : List String) : IO UInt32 := do
  let mut arcs := 0
  let begin ← IO.monoMsNow
  for n in List.range 10 do
    let st ← IO.monoMsNow
    let mut count := 0
    for j in List.range (stateCount n) do
      unless lowerChecker Probe.column n j do
        IO.eprintln s!"lower checker failed at ({n},{j})"
        return 1
      count := count + (arcsFor n j).length
    arcs := arcs+count
    IO.println s!"lower n={n} parents={stateCount n} arcs={count} ms={(← IO.monoMsNow)-st}"
  let mut charts := 0
  for j in List.range (stateCount 10) do
    unless topChecker Probe.column j do
      IO.eprintln s!"top checker failed at {j}"
      return 1
    charts := charts+(chartsFor j (stateAt 10 j)).length
    if (j+1)%100=0 then IO.println s!"top parents={j+1}"
  IO.println s!"all original bottom/top checkers true. lower_arcs={arcs} parents={stateCount 10} charts={charts} ms={(← IO.monoMsNow)-begin}"
  return 0
