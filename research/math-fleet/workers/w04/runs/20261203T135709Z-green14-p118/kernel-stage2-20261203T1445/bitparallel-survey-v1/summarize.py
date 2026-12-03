"""Compute descriptive weighted illustrations and bind all provenance and output files."""
import hashlib
import json
import lzma
from pathlib import Path
import zlib

HERE=Path(__file__).resolve().parent
def read(n):return json.loads((HERE/n).read_text())
def footprint(b):return {"raw":len(b),"zlib9":len(zlib.compress(b,9)),"xz6":len(lzma.compress(b,preset=6)),"sha256":hashlib.sha256(b).hexdigest()}
sel=read("selection.json");pool=read("result-pooled.json")
table=[]; weighted={};hints=b"";allpairs=b""
for leaf,st in zip(sel["leaves"],sel["strata"]):
    s=read(f"state-{leaf}.json");r=read(f"result-{leaf}.json");tr=r["per_leaf"][str(leaf)]
    assert tr==pool["per_leaf"][str(leaf)]
    assert tr["split_lanes"]==s["planner"]["splits"]
    h=(HERE/"traces"/f"{leaf}.hints.bin").read_bytes()
    t=(HERE/"traces"/f"{leaf}.topology.bin").read_bytes()
    hints+=h;allpairs+=t+h
    row={"leaf":leaf,"rank_zero_based":s["rank"],"population_weight":st["count"],"original_nodes":s["original_nodes"],"planned_dfs_nodes":s["planner"]["nodes"],
      "splits":tr["split_lanes"],"lanes":tr["total_lanes"],"individual_sweeps":r["total_sweeps"],"individual_lane_sweeps":r["lane_sweeps"],
      "batches":r["batch_count"],"peak_batch":r["max_batch_lanes"],"hints_raw":tr["hints_only"]["raw"],"hints_xz6":tr["hints_only"]["xz6"],
      "hints_zlib9":tr["hints_only"]["zlib9"],"tight_topology_hints_xz6":tr["bit_topology_plus_hints"]["xz6"],"cpu":r["timing_cpu_seconds"]}
    for k in ("splits","lanes","individual_lane_sweeps","hints_raw","hints_xz6","hints_zlib9","tight_topology_hints_xz6"):
        weighted[k]=weighted.get(k,0)+st["count"]*row[k]
    table.append(row)
wide=json.loads((HERE.parent/"bitparallel-wide-v1/comparison.json").read_text());s=wide["profile_seconds"]
target=1800
report={"sampling":"Purposeful, one per octile of the archived node counts. Uncertainty and variation within octiles are unmeasured. Estimates are illustrative, not statistical lower or upper bounds.",
    "population":sel["population"],"rows":table,"complete_closure_per_selected_root":True,
    "all_pooled_per_leaf_artifacts_equal_individual":True,"all_adaptive_split_counts_equal_independent_native_planner":True,
    "observed":{"pooled_splits":sum(x["splits"] for x in table),"pooled_lanes":pool["total_lanes"],"pooled_sweeps":pool["total_sweeps"],"pooled_batches":pool["batch_count"],
        "pooled_lane_sweeps":pool["lane_sweeps"],"pooled_max_batch":pool["max_batch_lanes"],"pooled_mean_nominal_occupancy":pool["occupancy_over_nominal_slots"],
        "pooled_cpu_seconds":pool["timing_cpu_seconds"],"combined_hints":footprint(hints),"combined_topology_and_hints":footprint(allpairs),
        "full_pooled_heterogeneous_check":pool["sampled_heterogeneous_reference"][0]},
    "weighted_illustrations":weighted,"nominal_seconds_from_weighted_lanes_at_6_sweeps":weighted["lanes"]*s/8192,
    "nominal_seconds_if_per_leaf_lane_sweeps_scaled_at_full_width_linear_per_sweep":weighted["individual_lane_sweeps"]*s/(8192*6),
    "nominal_splits_that_fit_1800_seconds":(target*8192/s-sel["population"])/2,
    "sensitivity_projected_splits_if_last_stratum_cost_assumed_zero":weighted["splits"]-table[-1]["splits"]*table[-1]["population_weight"],
    "scope_limit":"No new Lean execution, no complete 924-residual experiment, no proof. Repeated-lane measured time includes input replication and literal equality, so repacking distinct states could change the kernel cost."}
(HERE/"summary.json").write_text(json.dumps(report,indent=2)+"\n")
print(report["weighted_illustrations"])
