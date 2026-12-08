'use strict';
const {integerPolynomials}=require('../verify_eight_seven_chords.js'),{realAlgebraicBoxes}=require('../two_triangle_real_algebraic.js'),{scaledPentagonKernel}=require('./scaled-kernel.js'),{alignedSupports}=require('./scaled-supports.js'),{scaledPentagonReal}=require('./scaled-real.js'),assert=require('node:assert/strict');
const F=integerPolynomials(),K=scaledPentagonKernel(),s=alignedSupports(K,F),grade=scaledPentagonReal(K,F,realAlgebraicBoxes);
assert.deepEqual({generic:s.generic,possibleOldCoincidence:s.oldCoincidence,atoms:s.atoms.map(v=>[v.f,v.ids.length])},require('./scaled-angle-counts.json'));
const start=Number(process.argv[2]);if(!Number.isInteger(start)||start<0||start>=s.atoms.length||start%10)throw Error('invalid support tranche');console.log(JSON.stringify(s.atoms.slice(start,start+10).map((q,j)=>grade(q,start+j)),null,2));
