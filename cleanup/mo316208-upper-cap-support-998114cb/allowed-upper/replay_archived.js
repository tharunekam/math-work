// Unchanged gen10 replay rechecks finite exposed Q graphs, lower paths, and exact costs.
'use strict';
const fs=require('fs'),path=require('path'),vm=require('vm'),crypto=require('crypto');
const base=__dirname, archive=path.join(base,'inputs');
const get=(name)=>fs.readFileSync(path.join(archive,name));
const read=(name)=>JSON.parse(get(name));const code=get('independent_replay.js');
if(crypto.createHash('sha256').update(code).digest('hex')!=='e41aa0eac6fb79b850e5c7d58e8bb168d5e0320dad6356f3e5fde86d60445bba')throw Error('archived source digest');
const run=vm.runInNewContext(code.toString()+'\n;independentReplay',{require:{main:false},module:{}});
const q=read('Q-menus.json'),orig=read('normal-port-menu.json'),target=read('normal-target-spins.json');
const maps=JSON.parse(fs.readFileSync(path.join(base,'allowed_maps.json')));
const choices=JSON.parse(fs.readFileSync(path.join(base,'witness_choices.json')));
let orbits=0,exposed=0,lower=0;
for(const [i,U] of maps.entries()){
 const r=run(q,orig,{...target,settings:{...target.settings,target:U}}), selected=choices.maps[i].choice_ids;
 for(const [j,x] of r.selected.entries()){
  const row=choices.forest_records[String(x.t)][selected[j]];
  if(JSON.stringify(row.lower)!==JSON.stringify(x.lower))throw Error('chosen physical lower record mismatch');
 }
 orbits+=r.abstract_cases;exposed+=r.exposed_finite_checks;lower+=r.lower_forests_replayed;
}
console.log(JSON.stringify({status:'archived replay passed',map_count:maps.length,selected_abstract_orbits:orbits,exposed_graph_checks:exposed,repeated_lower_cost_checks:lower,existing_unique_lower_forests:70,actual_full_permutations:0}));
