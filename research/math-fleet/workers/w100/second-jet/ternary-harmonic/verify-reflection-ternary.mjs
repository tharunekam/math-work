// Verifies 63 signed row-module identities for the plane-reflection case.
import assert from "node:assert/strict";
import {tensor,coefficientMatrices,homogeneousRows,verify} from "./verify-harmonic-ternary.mjs";

function form(c,a,b,u,w){return tensor([u,0,a,w,0,0,0,b,0,c]);}
const shapes=Array.from({length:5},(_,i)=>form(...Array.from({length:5},(_,j)=>Number(i===j))));
const base=coefficientMatrices(shapes);
// c² w(a−c), c a b(a−c), c b u(a−c), in coefficient order (c,a,b,u,w).
const terms=[[[2,1,0,0,1],[3,0,0,0,1]],[[1,2,1,0,0],[2,1,1,0,0]],[[1,1,1,1,0],[2,0,1,1,0]]];
const data=homogeneousRows(base,4,terms);
data.coefficients=Array.from({length:63},()=>[1,-1]);
const result=verify(data);
assert.equal(result.verified_integer_identities,63);
console.log(JSON.stringify(result,null,2));
