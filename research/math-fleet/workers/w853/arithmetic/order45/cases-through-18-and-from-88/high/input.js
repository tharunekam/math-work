'use strict';
const fs=require('node:fs'),p=require('node:path');
function raw(){const o={};for(let i=0;i<6;i++)Object.assign(o,JSON.parse(fs.readFileSync(p.join(__dirname,'stock','part-'+i+'.json'),'utf8')));if(Object.keys(o).length!==75)throw Error('stock sources');return o;}
function open(){return require('./order45').open(raw());}module.exports={open,raw};
