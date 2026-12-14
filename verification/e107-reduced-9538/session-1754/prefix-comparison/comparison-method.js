// Read-only comparison of previously accepted E107 receipt metadata.
// This does not run Lean or reauthenticate the original proof ZIPs.
function comparePrefixes(groups) {
  const root = "OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2";
  const canonical = Object.keys(groups["163"].native_canonical_inputs);
  function canonicalJSON(v) {
    if (v === null || typeof v !== "object") return JSON.stringify(v);
    if (Array.isArray(v)) return "[" + v.map(canonicalJSON).join(",") + "]";
    return "{" + Object.keys(v).sort().map(k => JSON.stringify(k) + ":" + canonicalJSON(v[k])).join(",") + "}";
  }
  const equal = (a, b) => canonicalJSON(a) === canonicalJSON(b);
  function record(g, n) {
    return groups[g].native_canonical_inputs[n] || groups[g].native?.[n] || groups[g].prefix_native?.[n];
  }
  const modules = [...canonical, root, root + "_H1_R2", root + "_H2_R2"].map(module => {
    const present = Object.keys(groups).filter(g => record(g, module));
    const equivalences = [];
    for (const group of present) {
      const r = record(group, module);
      const match = equivalences.find(e => equal(e.source, r.source) && equal(e.objects, r.objects));
      if (match) match.groups.push(group);
      else equivalences.push({groups:[group], source:r.source, objects:r.objects});
    }
    return {module, present, all_present_groups_equal:equivalences.length === 1, equivalences};
  });
  const consistency = {}, edges = [];
  for (const [group, summary] of Object.entries(groups)) {
    const stock = summary.stock_canonical || Object.fromEntries(Object.entries(summary.stock).map(
      ([stage, st]) => [stage, Object.fromEntries(Object.entries(st.modules).filter(([n]) => canonical.includes(n)))]));
    let snapshots = 0;
    const stockMismatches = [];
    for (const [stage, mods] of Object.entries(stock)) for (const [module, r] of Object.entries(mods)) {
      snapshots++;
      const seed = summary.native_canonical_inputs[module];
      if (!equal(r.source, seed.source) || !equal(r.objects, seed.objects))
        stockMismatches.push({stage,module});
    }
    const native = summary.native_edges || Object.fromEntries(
      Object.entries(summary.native).filter(([n]) => !n.includes("Original") && !n.includes("Audit")).map(
        ([n,r]) => [n,Object.fromEntries(Object.entries(r.imports).map(([dep,b]) => [dep,b.objects]))]));
    let edgeCount = 0;
    const mismatches = [];
    for (const [module, bindings] of Object.entries(native)) for (const [dependency, imported] of Object.entries(bindings)) {
      if (![...canonical,root,root+"_H1_R2",root+"_H2_R2"].includes(dependency)) continue;
      const selectedFrom = record("163",dependency) ? "163" : "256";
      const selected = record(selectedFrom,dependency);
      const matched = !!selected && equal(imported,selected.objects);
      edgeCount++;
      edges.push({group,module,dependency,selected_from_group:selectedFrom,imported_objects:imported,
                  selected_objects:selected?.objects || null,complete_family_equal:matched});
      if (!matched) mismatches.push({module,dependency});
    }
    consistency[group] = {stock_stages:Object.keys(stock),stock_canonical_snapshots:snapshots,
      stock_mismatches:stockMismatches,retained_prefix_edges:edgeCount,prefix_edge_mismatches:mismatches};
  }
  return {modules,consistency,edges,
    runtime_records_equal:Object.fromEntries(Object.entries(groups).map(([g,s])=>[g,equal(s.runtime,groups["163"].runtime)])),
    total_stock_snapshots:Object.values(consistency).reduce((n,x)=>n+x.stock_canonical_snapshots,0),
    total_retained_prefix_edges:edges.length};
}
