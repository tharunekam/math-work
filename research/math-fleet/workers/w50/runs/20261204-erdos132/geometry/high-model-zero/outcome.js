'use strict';
const assert=require('node:assert/strict'),{integerPolynomials}=require('../verify_eight_seven_chords.js'),{realAlgebraicBoxes}=require('../two_triangle_real_algebraic.js'),{modelZeroPencil}=require('./pencil.js'),{projectionAlgebra}=require('./projection-algebra.js'),{modelZeroAtoms}=require('./u-atoms.js'),{torsionTails}=require('./torsion-tails.js');
const F=integerPolynomials(),K=modelZeroPencil(),A=projectionAlgebra(F),rows=Array.from({length:32},(_,i)=>require('./rows/u-'+i+'.json').rows).flat(),atoms=modelZeroAtoms(rows,F),records=Array.from({length:15},(_,i)=>require('./real-rotations/slice-'+5*i+'.json')).flat();
assert.equal(atoms.generic,10);assert.equal(atoms.atoms.length,71);assert.equal(records.length,71);
for(const [i,r] of records.entries()){assert.equal(r.i,i);assert.equal(r.f,atoms.atoms[i].f);for(const z of r.fibers){assert(z.primaryBound<=10);if(!z.pending.length)assert(z.mutualBound<=10);}}
const fibers=records.flatMap(r=>r.fibers),tails=torsionTails(records,K,A,F,realAlgebraicBoxes);
assert.deepEqual(tails.map(q=>[q.order,q.grade.map(g=>g.upper)]),[[7,[0,0,0,0,0]],[6,[1,1,1,1]]]);
const receipt={sections:45,triples:rows.length,unconditionalTriples:atoms.wild.length,generic:atoms.generic,traceSupports:atoms.atoms.length,realTraces:fibers.length,intervalNodes:fibers.reduce((a,z)=>a+z.nodes,0),terminalBoxes:fibers.reduce((a,z)=>a+z.terminalBoxes,0),cyclotomicBoxes:tails.flatMap(z=>z.grade).length,offCircleMaximumUpper:10,maximumWithExactlySixOnCircleUpper:16};
assert.deepEqual(receipt,require('./outcome.json'));console.log(JSON.stringify(receipt));
