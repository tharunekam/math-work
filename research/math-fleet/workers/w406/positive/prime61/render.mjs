import {readFileSync, writeFileSync} from "node:fs";

function renderPrime61(input) {
  const {namespace, parentNamespace, header, localRule, rows, external} = input;
  const factorSet = state => `{${state.X.join(",")}}`;
  const stateArgs = state => `${state.level} ${state.b} ${state.c} ${state.D} ${factorSet(state)}`;
  const stateKey = state => [state.level, state.b, state.c, String(state.D), state.X.join(",")].join("|");
  const finiteIndex = new Map(rows.map((row, index) => [stateKey(row.state), index]));
  const externalIndex = new Map(external.map((state, index) => [stateKey(state), index]));
  function inject(index, count, proof) {
    let result = index === count - 1 ? proof : `Or.inl (${proof})`;
    for (let offset = 0; offset < index; offset++) result = `Or.inr (${result})`;
    return result;
  }
  function childProof(state) {
    const key = stateKey(state);
    if (finiteIndex.has(key)) {
      return inject(0, 4, inject(finiteIndex.get(key), rows.length, "⟨rfl,rfl,rfl,rfl,rfl⟩"));
    }
    if (!externalIndex.has(key)) throw new Error("Missing exact child " + key);
    const index = externalIndex.get(key);
    return inject(index + 1, 4, ["ha", "hb", "hc"][index]);
  }
  const lines = [
    header.trimEnd(),
    "",
    "section",
    "",
    "set_option maxRecDepth 32768 in",
    "set_option maxHeartbeats 10000000 in",
    `theorem main : H1 → H2 → H3 → ${parentNamespace}.H1 := by`,
    "    have fromFinset {α : Type} (s : Finset α) (p : α → Prop)",
    "        (h : ∀ x : s, p x) : ∀ x ∈ s, p x := fun x hx => h ⟨x, hx⟩",
    localRule.trimEnd(),
    `    change (∃ W : Family, W ${stateArgs(external[0])} ∧ valid W) →`,
    `      (∃ W : Family, W ${stateArgs(external[1])} ∧ valid W) →`,
    `      (∃ W : Family, W ${stateArgs(external[2])} ∧ valid W) →`,
    `      (∃ W : Family, W ${stateArgs(rows[0].state)} ∧ valid W)`,
    "    rintro ⟨A,ha,za,sa⟩ ⟨B,hb,zb,sb⟩ ⟨C,hc,zc,sc⟩",
  ];
  for (const row of rows) {
    const state = row.state;
    const witness = row.witness;
    const children = witness.children;
    const name = `step${row.preorder}`;
    const suffix = children.length ? "" : " :";
    lines.push(`    have ${name} (W : Family)${suffix}`);
    for (const [index, child] of children.entries()) {
      lines.push(`        (h${index} : W ${stateArgs(child)})${index === children.length - 1 ? " :" : ""}`);
    }
    lines.push(`        step W ${state.level - 1} ${state.b} ${state.c} ${state.D} ${factorSet(state)} := by`);
    lines.push(`      refine Or.inr ⟨${witness.z},${witness.H},${witness.e},`);
    for (let index = 0; index < state.X.length; index++) {
      const value = `(${witness.costs[index]}/${witness.scale} : ℚ)`;
      const part = index === 0 ? `(fun f => if f=${state.X[index]} then ${value}` :
        index === state.X.length - 1 ? `else ${value}),` :
        `else if f=${state.X[index]} then ${value}`;
      lines.push(`        ${part}`);
    }
    lines.push(
      `        (${witness.rate}/${witness.scale} : ℚ),`,
      "        by decide +kernel, by decide +kernel, by decide +kernel,",
      "        by decide +kernel, by decide +kernel, by decide +kernel,",
      "        by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩",
      "      intro k j U hU",
      "      dsimp only [v]",
      "      intro hk hlo hhi hy hn",
    );
    if (children.length === 0) {
      if (BigInt(witness.z) !== BigInt(state.b) + 1n) throw new Error("Nonempty interval needs explicit coverage");
      lines.push("      omega");
      continue;
    }
    const candidate = "2^k.val*3^j.val*(∏f∈U,f)-1";
    const equations = children.map(child =>
      `(${candidate}=${child.b} ∧ (${state.c}-j.val)=${child.c} ∧\n` +
      `          (${state.D}*2^k.val)=${child.D} ∧\n` +
      `          insert (${candidate}) (${factorSet(state)} \\ U)=${factorSet(child)})`);
    lines.push(
      "      have hmem : " + equations.join(" ∨\n        ") + " := by",
      "        revert k j U hU hk hlo hhi hy hn",
      "        intro k j",
      "        apply fromFinset",
      "        revert k j",
      "        decide +kernel",
      "      rcases hmem with " + children.map(() => "⟨hy,hc,hD,hX⟩").join(" | "),
    );
    for (const index of children.keys()) {
      lines.push("      · rw [hX,hy,hc,hD]", `        exact h${index}`);
    }
  }
  lines.push("    let Finite : Family := fun l b c D X =>");
  lines.push(rows.map(row => {
    const state = row.state;
    return `      (l=${state.level} ∧ b=${state.b} ∧ c=${state.c} ∧ D=${state.D} ∧ X=${factorSet(state)})`;
  }).join(" ∨\n"));
  lines.push(
    "    let V : Family := fun l b c D X =>",
    "      Finite l b c D X ∨ A l b c D X ∨ B l b c D X ∨ C l b c D X",
    "    have liftStep (W : Family) (hin : ∀ l b c D X, W l b c D X → V l b c D X)",
    "        (l b c D : ℕ) (X : Finset ℕ) (h : step W l b c D X) : step V l b c D X := by",
    "      rcases h with h | ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,hsub⟩",
    "      · exact Or.inl h",
    "      · refine Or.inr ⟨z,H,e,cost,rate,he,hH,aff,base,hcost,hm,hs,hp,ht,?_⟩",
    "        intro k j U hU",
    "        dsimp only [v]",
    "        intro hk hlo hhi hy hn",
    "        exact hin _ _ _ _ _ (hsub k j U hU hk hlo hhi hy hn)",
    `    refine ⟨V, ${childProof(rows[0].state)}, ?_, ?_⟩`,
    "    · intro b c D X h",
    "      rcases h with h | h | h | h",
    "      · simp [Finite] at h",
    "      · exact za _ _ _ _ h",
    "      · exact zb _ _ _ _ h",
    "      · exact zc _ _ _ _ h",
    "    · intro l b c D X h",
    "      rcases h with h | h | h | h",
    "      · dsimp only [Finite] at h",
    "        rcases h with " + rows.map(() => "h").join(" | "),
  );
  for (const row of rows) {
    lines.push(
      "        · rcases h with ⟨hl,rfl,rfl,rfl,rfl⟩",
      `          obtain rfl : l=${row.state.level - 1} := by omega`,
      `          exact step${row.preorder} V`,
    );
    for (const child of row.witness.children) lines.push(`            (${childProof(child)})`);
  }
  for (const [index, family] of ["A", "B", "C"].entries()) {
    const proof = inject(index + 1, 4, "h");
    lines.push(`      · exact liftStep ${family} (fun _ _ _ _ _ h => ${proof}) _ _ _ _ _ (${["sa", "sb", "sc"][index]} _ _ _ _ _ h)`);
  }
  lines.push("", "end", "", `end ${namespace}`, "");
  return lines.join("\n");
}

if (process.argv.length !== 4) {
  throw new Error("Expected the exact renderer input JSON and output Lean path");
}
const input = JSON.parse(readFileSync(process.argv[2], "utf8"));
writeFileSync(process.argv[3], renderPrime61(input));
