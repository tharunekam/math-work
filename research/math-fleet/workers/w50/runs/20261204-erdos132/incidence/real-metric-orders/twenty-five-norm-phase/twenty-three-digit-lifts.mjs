import {build,search} from './seventeen-digit-lifts.mjs';
import {cohort,refinedTest} from './nineteen-digit-ten-lifts.mjs';
import {certifyDirections,affineDirectionMasks} from './twenty-one-digit-eleven-lifts.mjs';
import {twoFullLines} from './translated-pentagons.mjs';
const B=[0,3,3,3,3], lifts=[];
for(const mode of ['ring','tangent']){
 const r=cohort(B,23,mode),v=refinedTest(r),table=build(mode),closures={nodes:0,leaves:0,equilateral:0};
 for(const {palette,W} of r.feasible) {
  if(W.length!==23)throw Error('invalid broad witness size');
  for(let i=0;i<W.length;i++)for(let j=0;j<i;j++)if(!palette.includes(table[W[i]][W[j]]))throw Error('positive control');
 }
 function inspect(P){
  closures.leaves++;const observed=new Set();let triangle=false;
  for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
   const h=table[P[i]][P[j]];observed.add(h);
   if(!triangle)for(let k=0;k<j;k++)if(table[P[i]][P[k]]===h&&table[P[j]][P[k]]===h){triangle=true;break;}
  }
  if(observed.size!==12||!triangle)throw Error('surviving nonaffine clique');
  closures.equilateral++;
 }
 if(mode==='ring'&&v.remain.length)throw Error('surviving ring palette');
 for(const {palette} of v.remain)search(table,mode,palette,'nonaffine',closures,23,null,null,inspect);
 lifts.push({mode,broad:r.broad,feasible:r.feasible.length,positive:r.feasible[0],refined:v.stats,remaining:v.remain.map(x=>x.palette),closures});
}
const {slopes,masks}=affineDirectionMasks(B),graphs=[];
for(const {D,examples} of masks){
 const g=certifyDirections(23,D),rest=g.left||[];
 const failures=rest.filter(U=>!twoFullLines(new Set(Array.from({length:25},(_,i)=>i).filter(x=>!U.includes(x))),D));
 if(failures.length)throw Error('unresolved affine arrangement');
 graphs.push({D,examples,complements:g.count,increment:g.covered,translatedPentagons:rest.length});
}
if(lifts[1].closures.leaves!==534336||graphs.length!==49)throw Error('unexpected census');
console.log(JSON.stringify({lifts,slopes,graphs},null,2));
