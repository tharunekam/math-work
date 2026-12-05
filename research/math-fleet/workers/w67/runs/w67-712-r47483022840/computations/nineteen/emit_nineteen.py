"""Emit a concrete matching obstruction for one published order-18 mask."""
def emit(row):
    ns='NineteenSeed'+str(row['seed']).zfill(2)
    lines=['import FleetHelpers.NineteenMatchingGeometry',f'namespace FleetHelpers.{ns}',
           'open FleetHelpers.HeavyMatchings FleetHelpers.NineteenMatchingGeometry',
           'set_option maxHeartbeats 4000000','set_option maxRecDepth 20000',
           f'def old : Nat := {row["old"]}']
    for i,m in enumerate(row['matchings']):
        es=','.join(f'({x},{y})' for x,y in m)
        lines.extend([f'def m{i} : List Pair := [{es}]',f'theorem valid{i} : legalMatching old m{i} = true := by decide +kernel'])
    ms=','.join('m'+str(i) for i in range(len(row['matchings'])))
    lines.extend([f'def matchings := [{ms}]','theorem smaller : (pairs.filter (fun e => decide (e ∉ matchings.flatten))).length < 90 := by decide +kernel',
       'theorem blocks (link : Pair → Bool) (d : Nat → Nat) (size : (pairs.filter link).length = 90)',
       '    (total : ((List.range 18).map d).sum = 180)',
       '    (cuts : ∀ e, heavy old e = true → 20 + (if link e then 1 else 0) ≤ d e.1 + d e.2) : False := by',
       '  apply exclude old matchings _ smaller link d size total cuts',
       '  intro es h','  simp only [matchings, List.mem_cons, List.not_mem_nil, or_false] at h',
       '  rcases h with '+' | '.join('rfl' for _ in row['matchings'])])
    lines.extend('  · exact valid'+str(i) for i in range(len(row['matchings'])))
    lines.extend(['#print axioms blocks',f'end FleetHelpers.{ns}',''])
    return '\n'.join(lines)
