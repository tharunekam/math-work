namespace Fleet107.TreeSmoke

def initialTree : ClauseTree :=
  (treeBuild 2 [taut, ⟨2, 0⟩, ⟨0, 2⟩]).1

example : treeRead initialTree 0 = taut := by decide +kernel
example : treeRead initialTree 1 = ⟨2, 0⟩ := by decide +kernel
example : treeRead initialTree 2 = ⟨0, 2⟩ := by decide +kernel
example : treeRead initialTree 3 = taut := by decide +kernel

def updatedTree := treeNext initialTree 3 ⟨1, [2], empty⟩

example : treeRead updatedTree 3 = empty := by decide +kernel
example : treeRead updatedTree 1 = treeRead initialTree 1 := by decide +kernel
example : treeRead updatedTree 2 = treeRead initialTree 2 := by decide +kernel

#print axioms Fleet107.unsat_of_tree
end Fleet107.TreeSmoke
