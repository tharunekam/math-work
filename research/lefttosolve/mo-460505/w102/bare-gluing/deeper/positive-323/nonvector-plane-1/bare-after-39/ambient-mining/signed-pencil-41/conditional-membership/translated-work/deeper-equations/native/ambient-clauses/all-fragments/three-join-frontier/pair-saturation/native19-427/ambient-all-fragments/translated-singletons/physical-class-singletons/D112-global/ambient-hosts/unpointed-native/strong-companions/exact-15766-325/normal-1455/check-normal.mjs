import fs from "node:fs";
const [prior,stage,...cases]=process.argv.slice(2).map(p=>JSON.parse(fs.readFileSync(p,"utf8")));
const eq=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error("normal 1455 comparison failed");};
const normal=prior.geometry.normal_to_hosts_and_marks;
eq(normal[1455],{"110971":[9171,9172]});
eq(prior.signed_281_totals_by_hyperplane[1455],[803,1495,1728]);
eq(cases.map(r=>r.original_id).sort((a,b)=>a-b),[9171,9172]);
for(const r of cases){
  eq([r.first_host,r.second_host,r.cpp_exit,r.hypotheses.D112,r.hypotheses.D889,r.hypotheses.joint_hyperplane_normal],[15766,110971,0,1637,261,1455]);
  eq(r.open,[]);eq(r.size,r.direct_cpp_replay.nodes);
}
let first=normal[891],second=normal[1173];
eq(stage.remaining_markings,Object.values(first).flat().length+Object.values(second).flat().length);
eq(stage.remaining_whole_geometries,Object.keys(first).length+Object.keys(second).length);
eq(stage.remaining_281_values.length,51);
eq(stage.remaining_281_values,[...prior.signed_281_totals_by_hyperplane[891],...prior.signed_281_totals_by_hyperplane[1173]].sort((a,b)=>a-b));
eq(stage.additional_decisions,cases.reduce((n,r)=>n+r.size,0));
eq(stage.additional_empty_groups,cases.reduce((n,r)=>n+r.direct_cpp_replay.empty_groups,0));
console.log(JSON.stringify({remaining_normals:[891,1173],remaining_marks:stage.remaining_markings,remaining_hosts:stage.remaining_whole_geometries,remaining_totals:stage.remaining_281_values.length,new_closed:cases.length}));
