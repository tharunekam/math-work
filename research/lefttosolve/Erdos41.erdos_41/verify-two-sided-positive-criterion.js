"use strict";

function unsigned(row, h) {
  const values = new Set();
  function walk(first, left, sum) {
    if(!left) {
      if(values.has(sum)) return false;
      values.add(sum);
      return true;
    }
    for(let i=first;i<row.length;++i)
      if(!walk(i,left-1,sum+row[i])) return false;
    return true;
  }
  return walk(0,h,0);
}

function positive(row) {
  const labels=new Set();
  for(const b of row)
    for(let i=0;i<row.length;++i)
      for(let j=i;j<row.length;++j) {
        const y=b-row[i]-row[j];
        if(y<=0)continue;
        if(labels.has(y))return false;
        labels.add(y);
      }
  return true;
}

function orientations(row) {
  const left=row.every((m,i)=>positive(row.slice(i).map(a=>a-m)));
  const right=row.every((M,i)=>positive(row.slice(0,i+1).map(a=>M-a)));
  return [left,right];
}

let tested=0, trueRows=0, leftOnly=0, rightOnly=0;
for(let mask=0;mask<(1<<16);++mask) {
  const row=[];
  for(let a=0;a<16;++a) if(mask & (1<<a)) row.push(a);
  const b3=unsigned(row,3), [left,right]=orientations(row);
  if(b3 !== (left && right))throw Error("full criterion failed");
  ++tested; trueRows+=Number(b3);
  leftOnly+=Number(left && !right); rightOnly+=Number(right && !left);
}
const N=10000;
const forced=[0,N-100,N-10,N-1,N,2*N-111];
const [forward,backward]=orientations(forced);
if(!unsigned(forced,2)||unsigned(forced,3)||!forward||backward)throw Error("one-sided example");
const split=[0,N+5,N+10,3*N,3*N+1,4*N-14];
const same=[0,N-7,N,N+2,N+10,2*N+5];
for(const row of [split,same])if(!unsigned(row,2)||unsigned(row,3))throw Error("sharp diameter examples");
console.log(JSON.stringify({tested,trueRows,leftOnly,rightOnly,forward,backward}));
