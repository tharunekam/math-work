import {build,search} from "./seventeen-digit-lifts.mjs";
import {correctionPalettes} from "./matched-domain-search.mjs";
const size=Number(process.argv[2]||22);
if(!Number.isInteger(size)||size<20||size>25)throw Error("expected 20 through 25 representatives");
const rows=[];
for(const mode of ["ring","tangent"]){
 const table=build(mode),stats={nodes:0},row={size,mode,portfolios:0,feasible:0,examples:[]};
 for(const {palette,multiplicity} of correctionPalettes([0,3,2,2,2],mode)){
  const found=search(table,mode,palette,mode==="ring"?"broad":"nonaffine",stats,size);
  row.portfolios+=multiplicity;
  if(found){
   row.feasible+=multiplicity;
   if(row.examples.length<2)row.examples.push({palette,found});
  }
 }
 rows.push({...row,nodes:stats.nodes});
}
console.log(JSON.stringify(rows,null,2));
if(size>=22&&rows.some(r=>r.feasible))throw Error("unexpected dense lift");
