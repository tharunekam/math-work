'use strict';
const fs = require('node:fs'), path = require('node:path'), cp = require('node:child_process'), assert = require('node:assert/strict');
const K='./base/kernel', B='./base/stock';
const stockInputs={...require(B+'/stock-inputs.json'),'energy-dual-check.js':fs.readFileSync(path.join(__dirname,B,'energy-dual-check.js'),'utf8')};
const loader=require(B+'/loader'), original=loader(stockInputs), fast=loader({...stockInputs,'four-block-certificate.js':fs.readFileSync(path.join(__dirname,'four-block-fast.js'),'utf8')});
const gram=require(K+'/gram/source/gram'), rows=require(K+'/gram/covariance/rows.json');
const result=require('./panel')(original,require(B+'/energy-dual').assign,require('./two-lag'),require('./fourth'),rows);
assert.deepEqual(result,require('./panel-receipt.json'));
console.log(JSON.stringify(result));
