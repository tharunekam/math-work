#!/usr/bin/env node
'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const {signedMaskTable,verifyOne}=require('./signed_reflected_superlevels.js');
const {fullProfile}=require('./effective_signed_tail.js');
const state=signedMaskTable(31);
const observed=[];for(let size=18;size<=31;size++)observed.push(verifyOne(state,size));
const expected=[{"n":18,"total":0,"viable":0,"worst":0,"whole":{},"bound":0},{"n":19,"total":4,"viable":0,"worst":0,"whole":{},"bound":2},{"n":20,"total":0,"viable":0,"worst":0,"whole":{},"bound":0},{"n":21,"total":0,"viable":0,"worst":0,"whole":{},"bound":0},{"n":22,"total":8,"viable":0,"worst":0,"whole":{},"bound":4},{"n":23,"total":16,"viable":0,"worst":0,"whole":{},"bound":4},{"n":24,"total":70,"viable":2,"worst":-2,"whole":{"0/-2":2},"bound":4},{"n":25,"total":56,"viable":8,"worst":-1,"whole":{},"bound":19},{"n":26,"total":140,"viable":0,"worst":0,"whole":{},"bound":6},{"n":27,"total":204,"viable":8,"worst":-3,"whole":{},"bound":19},{"n":28,"total":788,"viable":8,"worst":-2,"whole":{},"bound":51},{"n":29,"total":1312,"viable":8,"worst":-1,"whole":{},"bound":28},{"n":30,"total":2828,"viable":16,"worst":-2,"whole":{},"bound":40},{"n":31,"total":1616,"viable":16,"worst":-1,"whole":{},"bound":28}];
assert.deepEqual(observed,expected);
const alpha=((11+Math.sqrt(117))/2)**(1/8);
assert.equal(Math.floor(Math.sqrt(2+alpha**34+alpha**(-34))),160);
assert.equal(Math.floor(Math.sqrt(2+alpha**29+alpha**(-29))),76);
const csv=fs.readFileSync('../enumeration/signed-sphere-polynomials-2-1024.csv','utf8').trim().split('\n').slice(1).map(s=>s.split(',').map(Number));
const bad=[],qbad=[];
for(let n=2;n<=160;n++){
 const signed=fullProfile(n,false);
 assert.deepEqual(signed,csv[n-2].slice(1));
 let tail=0;for(let d=signed.length-1;d>=1;d--){
 tail+=signed[d];if(tail<=31&&signed[d]>signed[d-1])bad.push([n,d,tail,signed[d-1],signed[d]]);}
 if(n<=76){const q=fullProfile(n,true);let u=0;for(let d=q.length-1;d>=1;d--){u+=q[d];if(u<=15&&q[d]>q[d-1])qbad.push([n,d,u,q[d-1],q[d]]);}}
}
assert.deepEqual(bad,[[2,1,5,1,2],[3,3,10,9,10],[3,2,19,4,9],[3,1,23,1,4]]);
assert.deepEqual(qbad,[[2,1,5,1,2],[3,2,8,3,4],[3,1,11,1,3],[4,3,15,5,6]]);
console.log(JSON.stringify({ordinary:[...state.tab[0]],observed,signedOriginalExceptions:bad,projectiveExceptions:qbad}));
