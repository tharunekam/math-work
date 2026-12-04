import sys,json,hashlib,pathlib,tempfile,itertools,time
x=json.loads(pathlib.Path(sys.argv[1]).read_text());started=time.monotonic();root=pathlib.Path("/workspace/scratch/53e3f53c6189");w=pathlib.Path(tempfile.mkdtemp(prefix="admissibility-cnf-",dir=root))
for n,s in x["sources"].items():(w/n).write_bytes(s.encode())
sys.path.insert(0,str(w))
from prior_model import exact_cover,pair,PYRAMIDS,cells
from system_geometry import problem
from endpoint import CROSS,P,QUADS
out=[]
for prior in x["expected"]:
 label=prior["label"]
 if label=="depth12-proof":
  groups,caps=pair(12,12);tiles,hv,n,cs=exact_cover(groups,caps)
 else:tiles,hv,n,cs,groups,caps=problem(region=label.split("-")[0])
 h=hashlib.sha256();h.update(f"p cnf {n} {len(cs)}\n".encode())
 for row in cs:h.update((" ".join(map(str,row))+" 0\n").encode())
 digest=h.hexdigest()
 assert digest==prior["cnf_sha256"] and n==prior["variables"] and len(cs)==prior["input_clauses"]
 forced=set().union(*groups)
 assert len(tiles)==prior["legal_placements"] and len(forced)==prior["required_cells"]
 assert [len(g) for g in groups]==prior["group_sizes"] and caps==prior["caps"]
 assert len(set(tiles))==len(tiles)
 assert all(len(cells(t))==5 and all(0<=a<35 and 0<=b<35 for a,b in cells(t)) and not cells(t).isdisjoint(forced) for t in tiles)
 assert set(tiles)=={t for t in PYRAMIDS if not cells(t).isdisjoint(forced)}
 assert all(groups[a].isdisjoint(groups[b]) for a in range(len(groups)) for b in range(a))
 if label!="depth12-proof":
  omitted=sorted(set(PYRAMIDS)-set(tiles));assert len(omitted)==4 and all(cells(t)<=CROSS for t in omitted)
 else:
  omitted=None
  assert groups[0]=={(r,c) for r in range(12) for c in range(17)}
  assert groups[1]=={(r,c) for r in range(12) for c in range(18,35)}
  assert groups[2]=={(r,17) for r in range(12)} and caps[2]==len(groups[2])
  assert groups[0]<=QUADS[0] and groups[1]<=QUADS[1]
  counter_rows=[];count=len(tiles)+len(hv)
  for group in groups[:2]:
   previous=[]
   for variable in [hv[p] for p in sorted(group)]:
    row=[count+1,count+2];count+=2
    counter_rows.append([-variable,row[0]])
    if previous:
     counter_rows.extend([[-previous[0],row[0]],[-previous[1],row[1]],[-variable,-previous[0],row[1]],[-variable,-previous[1]]])
    previous=row
  assert count==2820 and len(counter_rows)==2032 and cs[-2032:]==counter_rows and len(cs)-2032==74464
 row={"label":label,"variables":n,"input_clauses":len(cs),"cnf_sha256":digest,"legal_placements":len(tiles),"required_cells":len(forced),"group_sizes":[len(g) for g in groups],"caps":caps,"all_full_five_cell_footprints_verified":True,"all_legal_tiles_meeting_forced_region_included":True,"groups_pairwise_disjoint":True,"historical_retained_rup_steps":prior["published_reference"]["retained"],"historical_trimmed_proof_sha256":prior["trimmed_proof_sha256"],"new_solver_run":False,"new_rup_replay":False,"new_lean_compilation":False}
 if omitted is not None:row["only_omitted_tiles"]=omitted;row["all_omitted_tiles_inside_central_cross"]=True
 else:row.update({"middle_column_cap_is_vacuous":True,"physical_left_right_strip_subset_of_corresponding_corner":True,"incidence_prefix_rows":74464,"cap2_counter_rows":2032,"tile_variable_ids":[1,1584],"hole_variable_ids":[1585,2004],"counter_variable_ids":[2005,2820]})
 out.append(row)
sourceids={n:{"bytes":len(s.encode()),"sha256":hashlib.sha256(s.encode()).hexdigest(),"git_blob":hashlib.sha1(("blob "+str(len(s.encode()))+"\0").encode()+s.encode()).hexdigest()} for n,s in x["sources"].items()}
print(json.dumps({"passed":True,"kind":"exact_admissibility_input_regeneration_and_scope_audit","source_revision":"495a5e2f373c278093b098f5fce14fea72b1bca0","sources":sourceids,"cases":out,"source_P0":P[0],"source_P2":P[2],"accepted_double_index_for_A0":1,"accepted_double_index_for_A2":2,"requires_exact_fifteen_for_the_published_models":False,"no_cross_hole_bound_in_A0_A2_B":True,"elapsed_seconds":time.monotonic()-started,"new_solver_run":False,"new_rup_replay":False,"new_lean_compilation":False,"official_checked":False,"full_target_solved":False}))
