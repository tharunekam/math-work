#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const theta=4/7,pair=1-theta/4,lambda=Math.max((3/4)**(1/6),pair**(1/4));
const out={maxLength:11,words:0,disjointPairs:0,worstRatio:0};
function check(w){
 let far=0,mid=0,start=0;const blocks=[];
 for(let i=0;i<w.length;i++){if(w[i]==='F'){far++;continue;}
  if(w[i]==='M')mid++;blocks.push({r:i-start+1,end:w[i]});start=i+1;
 }
 let count=0,prod=1;
 for(let i=0;i<blocks.length;i++){
  const a=blocks[i],b=blocks[i+1];
  if(a.r===1&&a.end==='M'&&b&&b.r===1){prod*=4-theta;count++;i++;}
  else {const gain=2*(3/2)**(a.r-1);assert.ok(gain>=a.r+1);prod*=gain;}
 }
 prod*=(3/2)**(w.length-start);
 assert.ok(2*count>=Math.max(0,mid-2*far-1));
 const closed=2**w.length*(3/4)**far*pair**count;
 assert.ok(Math.abs(closed-prod)<1e-10*Math.max(1,closed));
 const ratio=(3/4)**far*pair**count/lambda**(far+mid);
 assert.ok(ratio<=pair**(-.5)+1e-12);
 out.worstRatio=Math.max(out.worstRatio,ratio);out.words++;out.disjointPairs+=count;
}
function visit(w){check(w);if(w.length<out.maxLength)for(const k of ['F','M','S'])visit(w+k);}
visit('');
out.worstRatio=Number(out.worstRatio.toFixed(12));
console.log(JSON.stringify(out));
