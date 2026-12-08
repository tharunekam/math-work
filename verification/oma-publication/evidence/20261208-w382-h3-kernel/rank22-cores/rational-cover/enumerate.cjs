"use strict";
const {fastEnumerateHalf}=require("../enumerate-free-halves.cjs");
const {relaxedCover,verifyCover}=require("./rational-cover.cjs");
const caps=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18,19,20,20,20,21,21,21,22,22,22,23,23,24];
const result=[];
fastEnumerateHalf(45,23,caps,word=>{
 const certificate=relaxedCover(word,caps);
 result.push(verifyCover(certificate,caps));
});
console.log(JSON.stringify(result));
