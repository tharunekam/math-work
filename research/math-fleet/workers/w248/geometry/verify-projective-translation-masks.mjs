import assert from "node:assert/strict";
import {projectiveMasks} from "./projective-translation-mask-kernel.mjs";
const expected=[[13,[13,0,1,4],1092],[17,[17,0,3],2448],[29,[29,0,1,5],12180],[37,[37,0,1,4,11],25308],[41,[41,0,3,6],34440],[53,[53,0,1,7,11,17],74412],[61,[61,0,1,4,5,20],113460],[73,[73,0,5,10,15,20],194472],[89,[89,0,3,6],null],[97,[97,0,5,10,15,20],null],[101,[101,0,1,5,14],null],[109,[109,0,1,4,5,26],null],[137,[137,0,3,6,26,29],null],[149,[149,0,1,5,29,36],null],[157,[157,0,1,4,13,14,17,122],null],[173,[173,0,1,10,14,23,24,57,140],null],[181,[181,0,1,4,5,16,43,137],null],[193,[193,0,5,10,15,20],null],[257,[257,0,3,6,43,80,108,155],null],[353,[353,0,3,6,13,80,108],null],[509,[509,0,1,5,21,26,30,94,123],null],[1009,[1009,0,11,22,33,44,55,66,77,88,99,110],null]];
let groups=0;
for(const [p,A,size] of expected){const z=projectiveMasks(p);assert.deepEqual(z.construct(),A);assert(z.valid(A));if(size){const a=z.audit(A);assert.equal(a.group,size);assert.equal(a.fail,0);groups+=size;}}
for(const p of [7,11,19,23]){const z=projectiveMasks(p);assert(!z.valid([0,1,2]));assert(z.audit([0,1,2]).fail>0);assert.equal(z.audit([0,1]).fail,0);}
console.log(JSON.stringify({examples:expected.length,projectiveElementsIndependentlyMatched:groups,largestExample:expected.at(-1)}));
