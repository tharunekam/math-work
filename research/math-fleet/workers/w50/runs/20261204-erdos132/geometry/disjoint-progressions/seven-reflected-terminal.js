'use strict';
const {grade}=require('./saturated-observers.js');
for(const d of [1,6]){const s={id:'reflected d='+d+', S=3',colors:7,p:[0,1],q:[['1','0'],['-1/2','0'],[d+'/4','0'],[d+'/4','0'],[d*d+'/4','0']]};console.log(JSON.stringify(grade(s)));}
