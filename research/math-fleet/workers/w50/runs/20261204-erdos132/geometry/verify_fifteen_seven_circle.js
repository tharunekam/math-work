'use strict';
const {circleField,octagonScale}=require('./verify_seven_low_hosts.js');
const {jointSeven}=require('./verify_seven_joint_coordinates.js');
const families=require('./seven-angular-charts.json').charts.continuous;
const expected=require('./fifteen-seven-circle-receipt.json');
const ring=circleField(16), tested={};
for(let mask=0;mask<256;mask++){
 const vertices=Array.from({length:8},(_,j)=>j).filter(j=>mask>>j&1);
 if(vertices.length!==4)continue;
 const steps=[...new Set(vertices.flatMap((b,j)=>vertices.slice(0,j).map(a=>Math.min(b-a,8-b+a))))].sort();
 const key=steps.join(',');
 if(!(key in tested))tested[key]=octagonScale(ring,steps);
}
const actual={octagon:tested,progression:jointSeven(families[0],{orderCap:12,minPinnedLabels:7})};
if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error('grade mismatch');
console.log('PASS four octagon step systems; seven-term progression bound',actual.progression.maximum);
