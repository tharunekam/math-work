function runV8RowControls(build,solve,factory) {
  const smallCases=[
    {name:"interval-positive",variables:1,rows:[[[0,1]],[[0,-1]]],bounds:[2,-1],expected:"optimal"},
    {name:"interval-negative",variables:1,rows:[[[0,1]],[[0,-1]]],bounds:[0,-1],expected:"exact-infeasible"},
    {name:"two-variable-negative",variables:2,rows:[[[0,1],[1,1]],[[0,-1]],[[1,-1]]],bounds:[1,-1,-1],expected:"exact-infeasible"},
    {name:"unbounded-feasible",variables:2,rows:[[[0,1],[1,-1]]],bounds:[-2],expected:"optimal"},
    {name:"zero-negative",variables:1,rows:[[]],bounds:[-1],expected:"exact-infeasible"}
  ];
  const records=smallCases.map(control=>{
    const model={options:Array(control.variables).fill(null),constraints:control.rows.map((terms,i)=>({terms,bound:control.bounds[i]}))};
    const result=solve(model,factory);
    if(result.status!==control.expected)throw Error(JSON.stringify({control,result}));
    return {name:control.name,result};
  });
  const group=[0,0,0,0,0,1,1,1,1,2,2,2,2];
  const rows=group.map(g=>group.reduce((mask,h,v)=>mask|(h===(g+1)%3?1<<v:0),0));
  const holes=[],triples=[];
  for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=b+1;c<13;c++){
    const vertices=[a,b,c],mask=(1<<a)|(1<<b)|(1<<c);
    const hole=group[a]===group[b]&&group[b]===group[c];
    const fork=vertices.some(v=>vertices.every(w=>w===v||(rows[v]>>w&1)));
    if(hole)holes.push(mask);
    triples.push({vertices,value:hole?-1:fork?0:1});
  }
  const signatures=Array.from({length:13},(_,v)=>holes.reduce((word,h,i)=>word|((h>>v&1)<<i),0));
  const degrees=Array.from({length:13},(_,v)=>triples.reduce((sum,t)=>sum+(t.vertices.includes(v)?t.value:0),0));
  const pair=[];
  for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)pair.push(triples.reduce((sum,t)=>sum+(t.vertices.includes(a)&&t.vertices.includes(b)?t.value:0),0));
  const model=build({index:-1,signatures,special_count:2,hole_count:18},{holes,degrees,score:156,pair_lower:pair,pair_upper:pair,only_rows:rows,local_clone_vertices:Array.from({length:13},(_,v)=>v)});
  const values=model.options.map(option=>option.kind==="row"||option.mask===0?1:0);
  for(const row of model.constraints)if(row.terms.reduce((sum,[column,value])=>sum+value*values[column],0)>row.bound)throw Error(row.label);
  return {small_lp_controls:records,cyclic:{score:156,ordinary:174,holes:18,row_options:model.row_options,
    low_set_columns:model.low_set_columns,constraints:model.constraints.length,all_constraints_pass:true}};
}
const build=require("./model.js");
const solve=require("./phase-one.js");
const createSimplex=require("./simplex.js");
console.log(JSON.stringify(runV8RowControls(build,solve,"return ("+createSimplex.toString()+")();"),null,2));
