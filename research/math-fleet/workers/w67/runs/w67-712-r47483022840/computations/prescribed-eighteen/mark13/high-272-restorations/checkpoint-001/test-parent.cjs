'use strict';
const {growMarked}=require('./marked-growth.cjs');
const {grow}=require('./restoration.cjs');
const {registry,lattice}=require('./physical.cjs');
const {coloured}=require('./refinements.cjs');
function testParent(id,w){
  const k=lattice(16),a=growMarked(w,false,'ternary'),b=growMarked(w,false,'binary');
  if(a.ret.length!==b.ret.length||a.ret.some((x,j)=>x!==b.ret[j]))throw Error('link restoration mismatch at parent '+id);
  const reg=registry(k);
  for(const link of a.ret)reg.insert(Uint8Array.from(grow(w,link,15),Number));
  return {id,word:w,physical:a.ret,ternary:a.st,binary:b.st,distinct:reg.words.map(v=>v.join('')),tests:reg.words.map(v=>coloured(k,v))};
}
module.exports={testParent};
