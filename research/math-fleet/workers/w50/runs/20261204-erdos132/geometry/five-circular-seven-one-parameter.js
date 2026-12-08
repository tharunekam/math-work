'use strict';
function fiveChart(id,table){const z=table.seven.terminal[id];if(!z||z.d!==1||z.H.length!==7)throw Error('expected terminal one-parameter seven-chord host');const m=Math.min(...z.P.map(p=>p[0]));return {h:z.h,classes:7,sites:z.P.map(([k,j])=>[k-m,j])};}
function gradedFive(id,table,grade){return {chart:id,...grade(fiveChart(id,table),5)};}
module.exports={fiveChart,gradedFive};
if(require.main===module){const {jointSix}=require('./verify_six_joint_coordinates.js'),table=require('./five-circular-high-direct-tori.json');console.log(JSON.stringify(gradedFive(Number(process.argv[2]),table,jointSix)));}
