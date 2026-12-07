import assert from 'node:assert/strict';
import {buildLineTable,projectTwoAxes} from './line-domains.mjs';
const known=[[97,0,0,97,98],[61,288,0,62,61],[50,300,61,50,51],[98,97,0,99,98],[45,196,0,45,46],[46,241,0,47,46],[12,288,61,12,13],[38,261,74,39,38],[27,261,46,27,28],[65,196,46,65,66],[96,0,254,97,96],[66,0,187,66,67],[89,0,98,90,89],[88,262,261,88,89],[62,287,199,63,62],[86,264,112,86,87],[84,97,265,84,85],[81,181,268,81,82],[31,256,229,31,32],[6,256,261,6,7],[30,256,199,31,30],[43,66,210,43,44],[11,97,254,12,11],[23,66,187,24,23],[75,181,192,75,76],[7,256,192,8,7],[72,109,192,72,73],[18,90,192,19,18],[80,183,112,81,80],[13,183,98,13,14],[93,90,98,93,94]];
let inventories=0, covers=0;
for(let width=2;width<=10;width++)for(let mask=1;mask<256;mask++){
 const labels=Array.from({length:8},(_,i)=>i+1).filter(k=>(mask>>(k-1))&1), expected=Array(2*labels.length).fill(0n);let total=0,required=(1<<labels.length)-1;
 function visit(x,used,path){if(x===width){total++;required&=used;for(const [code,start] of path)expected[code]|=1n<<BigInt(start);return;}
  for(let i=0;i<labels.length;i++)if(!(used>>i&1))for(let extra=0;extra<2;extra++){const next=x+labels[i]+extra;if(next<=width)visit(next,used|(1<<i),[...path,[2*i+extra,x]]);}}
 visit(0,0,[]);const actual=buildLineTable(labels,width).span(width);assert.equal(actual.feasible,total>0);assert.equal(actual.required,total?required:0);assert.deepEqual(actual.origins,expected);inventories++;covers+=total;}
for(let salt=0;salt<8;salt++){
 const hole=known.filter((tile,index)=>((index*17+salt*11)%31)<12+salt),fixed=known.filter(t=>!hole.includes(t));const labels=hole.map(t=>t[0]).sort((a,b)=>a-b);
 const actual=projectTwoAxes(350,350,fixed,labels,buildLineTable(labels,350));assert(actual.feasible);assert(hole.every(t=>actual.allowed(...t)));}
console.log({inventories,covers,partiallyFilled350:8});
