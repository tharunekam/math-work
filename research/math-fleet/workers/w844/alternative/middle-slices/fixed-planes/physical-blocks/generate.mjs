export function generate(original, segments) {
  const start = original.indexOf("private theorem delta65536", original.indexOf("namespace W844Interval4_1"));
  const stop = original.indexOf("end W844Interval4_1", start);
  if (start < 0 || stop < 0) throw Error("unrecognized interval certificate");
  const lines = [];
  let base = 0, total = 0;
  for (const {start, end, width, before, after, delta} of segments) {
    if (start !== base || before !== total || end !== start + width || after !== before + delta) throw Error("discontinuous physical block");
    const prev = start === 0 ? "initialState" : "m" + start;
    lines.push(`private noncomputable def physical${end} :
    PLift (W844MiddleSlice4_1.FixedPlanes.run ${width} 1 ${start} = (${delta} : ℤ)) :=
  ⟨by
    set_option maxRecDepth 200000 in
      set_option maxHeartbeats 4000000 in
        decide +kernel⟩

theorem m${end} : At ${end} (${after}) :=
  W844MiddleSlice4_1.W844Large4.midAdvance (A := ${start}) ${width} 1 (${delta}) ${prev}
    (he := (W844MiddleSlice4_1.FixedPlanes.run_eq ${width} 1 ${start}).symm.trans physical${end}.down)
    (hadd := by omega)`);
    base = end; total = after;
  }
  if (base !== 4718592 || total !== -385654186178) throw Error("wrong final state");
  return original.slice(0, start) + lines.join("\n\n") + "\n\n" + original.slice(stop);
}
