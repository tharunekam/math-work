'use strict';
const {joint272}=require('./joint272.cjs'),{grow}=require('./restoration.cjs'),{lattice,registry}=require('./physical.cjs'),{coloured}=require('./refinements.cjs');
function check272(id,word){const result=joint272(word),K=lattice(16),reg=registry(K);
for(const link of result.physical)reg.insert(Uint8Array.from(grow(word,link,15),Number));return {id,word,physical:result.physical,ternary:result.ternary,binary:result.binary,distinct:reg.words.map(v=>v.join('')),tests:reg.words.map(v=>coloured(K,v)),filter:result.filter};}
module.exports={check272};
