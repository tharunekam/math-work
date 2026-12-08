'use strict';
const {partial}=require('../four-short-ruler/partial-hosts.js');
const {census}=require('./low-projection.js'),{gradeRoots}=require('./low-real-sites.js');
function run(){
 const C=census(),fields=[];for(let n=0;n<C.roots.length;n+=64)fields.push(gradeRoots(C.roots,n,64));
 const survivors=fields.flatMap(q=>q.out);if(survivors.length!==1||survivors[0].root.p.join()!=='-1,2')throw Error('unexpected noncentral fiber');
 const pins=[-2,-1,1,2],partialHost=partial([1,4,9,16],true,{pins,excludeX:0,minimum:9});
 if(partialHost.palettes.length!==1)throw Error('unexpected ninth-site palette');
 const labels=partialHost.palettes[0].split(',').map(q=>{const [a,b]=q.split('/').map(Number);if(b!==1)throw Error('nonintegral label');return a;});
 const terminal=partial(labels,false,{pins});if(terminal.fail)throw Error('second rare distance absent');
 return {orbits:C.orbits,forms:C.forms,triples:C.genericTriples,genericMaximum:C.genericMaximum,polynomials:C.polynomials,realSteps:C.roots.length,specialized:survivors,partialHost,terminal};
}
if(require.main===module)console.log(JSON.stringify(run(),null,2));module.exports={run};