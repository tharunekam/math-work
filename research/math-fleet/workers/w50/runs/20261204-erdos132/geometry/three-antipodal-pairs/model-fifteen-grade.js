'use strict';
const match=require('./pair-forms.js'),angles=require('./pair-line-grade.js');
const h=match.rankOne();
if(h.allPlanes!==89||h.allExtra!==108||h.result.length)throw Error('one affine relation suffices');
const receipt=angles.execute();
if(receipt.out.some(q=>q.maximum>10))throw Error('possible seventeenth site');
if(JSON.stringify(receipt)!==JSON.stringify(require('./opposite-pair-receipt.json')))throw Error('changed opposite-pair receipt');
console.log(JSON.stringify(receipt));
