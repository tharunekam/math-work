"use strict";
const assert=require("node:assert/strict"),{permanent,split}=require("./toeplitz-hooks.cjs");
const natural=Array.from({length:32},(_,i)=>i),near=natural.map((x,i)=>[0,3,1,2][i]??x),word=near.slice();[word[30],word[31]]=[word[31],word[30]];
const P=permanent(natural).value,h=split(word,near),receipt={v:String(h.value),gap:String(h.value-P),n:32,early:[0,3,1,2],far:[30,31],classes:h.classes,peak:h.peak};assert.deepEqual(receipt,require("./mixed.json"));console.log(JSON.stringify(receipt));
