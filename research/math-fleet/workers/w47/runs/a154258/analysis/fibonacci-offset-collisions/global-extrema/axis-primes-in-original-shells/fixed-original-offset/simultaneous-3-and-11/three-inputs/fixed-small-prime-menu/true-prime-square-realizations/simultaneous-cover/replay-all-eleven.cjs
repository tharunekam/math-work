function replayOptimalCover(files,packs,cfg,replayMany){
 if(files.length!==11||packs.length!==11)throw Error("cover size");
 const catalog=new Map(cfg.menu.map(row=>[row.d,row.h])),seen=new Set,roots=new Set,rows=[];
 for(let i=0;i<11;i++){const pack=packs[i],q=replayMany(pack,cfg.root.n);if(q.exit!==0||q.number_by_input.join(",")!=="1,1,1"||q.common_cutoff!==60)throw Error("fiber shape");
   if(roots.has(q.m))throw Error("duplicate root");roots.add(q.m);for(const t of q.complete_small_true_primes){
     if(catalog.get(t.d)!==t.h)throw Error("wrong original catalog");seen.add(t.d)}
   rows.push({file:files[i],root:q.m,true_by_input:q.complete_small_true_primes.map(t=>({h:t.h,d:t.d,prime:t.p,labels:t.labels})).sort((a,b)=>a.h-b.h),
     all_positive_displacements:q.all_distinct_positive_residual_displacements,axis:q.actual_axis_displacements,shared:q.actual_shared_displacements,
     composite_exclusions:q.composite_obligations,prime_nodes:q.certified_prime_nodes,prime_edges:q.prime_factor_edges})}
 const sizes=[3,11,27].map(h=>cfg.menu.filter(x=>x.h===h).length);
 if(catalog.size!==28||seen.size!==28||sizes.join(",")!=="6,11,11"||Math.max(...sizes)!==rows.length)throw Error("not sharp cover");
 return{row_count:11,menu_size:28,menu_sizes_by_input:sizes,covered:[...seen].sort((a,b)=>a-b),rows,
 totals:{all_positive_displacements:rows.reduce((a,b)=>a+b.all_positive_displacements,0),composite_exclusions:rows.reduce((a,b)=>a+b.composite_exclusions,0),prime_nodes_counted_per_row:rows.reduce((a,b)=>a+b.prime_nodes,0)},
 optimality:"Every allowed root in this covering model has exactly one genuine small-shift prime for each one of the three inputs. One such root therefore covers at most one of the eleven outcomes at h=11. All eleven are required and the displayed eleven roots achieve the bound.",
 index_scope:"Each positive uses the original indices. Complete exact small shifts use F_s+F_t^2<9000. Axis and pairwise-intersection exclusions test all eligible original indices without that height restriction.",exit:0}}

const fs=require('node:fs'),path=require('node:path'),{replayMany}=require('../verify-common-profiles.cjs');
const files=["triple-01.json","triple-02.json","triple-03.json","triple-04.json","triple-05.json","triple-06.json","triple-07.json","triple-08.json","triple-09.json","alternative-order-certificates/10-65860852.json","triple-11.json"],cfg=JSON.parse(fs.readFileSync(path.join(__dirname,'input.json'),'utf8'));
console.log(JSON.stringify(replayOptimalCover(files,files.map(f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),'utf8'))),cfg,replayMany),null,2));
