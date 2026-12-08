'use strict';
const fs = require('node:fs'), path = require('node:path'), cp = require('node:child_process'), assert = require('node:assert/strict');
const K='./base/kernel', B='./base/stock';
const stockInputs={...require(B+'/stock-inputs.json'),'energy-dual-check.js':fs.readFileSync(path.join(__dirname,B,'energy-dual-check.js'),'utf8')};
const loader=require(B+'/loader'), original=loader(stockInputs), fast=loader({...stockInputs,'four-block-certificate.js':fs.readFileSync(path.join(__dirname,'four-block-fast.js'),'utf8')});
const gram=require(K+'/gram/source/gram'), rows=require(K+'/gram/covariance/rows.json');

module.exports=function setup(){const as=require(B+'/energy-dual').assign;return {o:original.get('natural-occupancy-21-36.json').find(q=>q.n===31),e:{rows},L:original.get('tangent').logBounds,as,t:require(K+'/training/train'),p:require(K+'/price'),fast,st:original,fit:require('./fit').fitAndCertify,arb:require('./arbitrary-check'),node:require('./node')};};
if(require.main===module){const [lead,eta,d,k,depth]=process.argv.slice(2).map(Number);if(!gram(rows,lead,31,eta,1000).positive)throw Error('invalid Gram certificate');const out=require('./sector')(module.exports(),d,k,lead,eta,depth);console.log(JSON.stringify(out));}
