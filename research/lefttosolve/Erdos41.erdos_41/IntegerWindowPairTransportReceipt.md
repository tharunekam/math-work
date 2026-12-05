# Finite pair transport checker receipt

The sources on research/math-fleet/w48 are AllPairShifts (`520029709b8ff1cf234fb0644bd998e7a6288637`), PairBinTransport (`4ed3daa131bbf9caee6039379d242f9e2f5b4bb2`), SelectedPairTransport (`c25ef7e155c926b25489c13f98512e27318d947a`) and IntegerWindowPairTransport (`95cf3d1c864d3025f0ff2e080e4c07c025ab675e`). The version was Lean 4.33.1 for x86_64-unknown-linux-gnu, release revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

In the directory containing the four sources, with the prior UncoloredShift object in that directory and ListTripleBridge in its parent, the following command was executed separately for each value of $m$ in the indicated dependency order.

```sh
export LEAN_PATH="$PWD:$PWD/..:/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/lib/lean"
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean -j1 -M500 -o "$m.olean" "$m.lean"
```

All four individual compiler invocations exited zero without warnings. For PairBinTransport the success also allowed the immediately following dependent compilation to start. Complete output of the four individual module checks follows.

```text
'Erdos41.AllPairShifts.padded_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.AllPairShifts.positive_shift_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.PairBinTransport.square_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.SelectedPairTransport.bin_cauchy' depends on axioms: [propext, Quot.sound]
'Erdos41.SelectedPairTransport.selected_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.IntegerWindowPairTransport.width_bounds' depends on axioms: [propext, Quot.sound]
'Erdos41.IntegerWindowPairTransport.occupied_bins' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.IntegerWindowPairTransport.integer_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
d34803b384bd024a7f78712f7c52962c3c166dec5fce3882925313d89918ea5b  AllPairShifts.lean
17e9c3798517644d84a2729baf73a11f793a0a1414e23c4fb28178e862d0032f  AllPairShifts.olean
713881018a874167b41f5fbd72dc2b6970de7934641b711a0f012d29e0c6bdb7  PairBinTransport.lean
fd9ad9ffabde9f61e38c06f405ee315be2ef7f1273cfc0d8d9d385afba99916a  PairBinTransport.olean
505359b1b5bff1a7711d47f0325a73de44fc2e6925593bb97fbac287fd3c515c  SelectedPairTransport.lean
4ec4dd43b6079fde02cfe677b936a34cf6d3db8da3b71cba542c87ef713fdb9c  SelectedPairTransport.olean
b1edbb5320df55bf71f724a3fb718606a3a3f780226cbb58bf1513add3926e72  IntegerWindowPairTransport.lean
c69b63fe59f1ae10e6864ecfc09f77042990a6dc33a299abfa6234a2b5bbff90  IntegerWindowPairTransport.olean
efd57357ae317b4ac1a819c759efb3aa9681ba9e6ce09b21773582550da53880  UncoloredShift.lean
cd703f67155c1e999aa65c40fab646acdd3627f8a37e84c22a788b66bde943c5  UncoloredShift.olean
```

An additional combined replay attempted after recording these object hashes was killed by the shared host during its first redundant invocation (status 137). The individual successful kernel checks above establish the listed finite results. The final theorem gives the selected-label inequality for actual integer windows, covering their actual sites by bins of width $\lceil L/m\rceil$. The unrestricted root is still open.
