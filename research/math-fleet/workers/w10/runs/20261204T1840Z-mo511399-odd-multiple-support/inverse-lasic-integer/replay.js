"use strict";
const assert=require("node:assert/strict");
const {inverseCyclic,integralGroup,generalized,inverseDivisor}=require("./construction");
const expected=require("./results.json");
const cs=inverseCyclic(600,6);
assert.deepEqual(cs.hist,expected.integralD.distinctNontrivialSectionsByTriple);
const previous=new Set;let w=0,c=0;
for(const row of cs.rich){const base=integralGroup(row,0,0,true),k=base.rank,r=k>=4?14:k===3?6:4;previous.add(base.abc.join("/"));const z=integralGroup(row,r);assert.equal(z.regs.length,z.marks.length);w+=z.words;c+=z.checks;}
assert.deepEqual([w,c],[expected.integralD.words,expected.integralD.checks]);
const v=generalized(expected.generalized.k,180,5,previous);assert.deepEqual(v.summary,expected.generalized.byK);
const extra=[];w=0;c=0;for(const row of v.pools){const z=integralGroup(row,0,0,true),k=z.rank,n=z.regs.length;if(n<1||k<3)continue;const r=k===4?(n===2?12:7):5;const q=integralGroup(row,r);w+=q.words;c+=q.checks;if(q.marks.length>q.regs.length)extra.push(q);}
assert.deepEqual([w,c,extra],[expected.generalized.words,expected.generalized.checks,expected.generalized.new]);
assert.deepEqual(inverseDivisor(100000),expected.integralD.directDivisors);
console.log(JSON.stringify({positive:extra,assertions:"passed"}));
