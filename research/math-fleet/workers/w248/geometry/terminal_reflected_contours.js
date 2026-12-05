#!/usr/bin/env node
'use strict';

// Tree of native hexagons in the projective modular Cayley graph.
// Edge colors: 2 = farthest set, 1 = one-neighbor boundary, 0 = elsewhere.
// A translation-neighbor flag 3 records a color-2 vertex with color-2 rotation mate.
let limit = 16;
const infinity = 1000000;
const encode = (a,b,x,y) => ((3*a+b)*4+x)*4+y;
const flag = (a,b) => a===2 && b===2 ? 3 : a;

function validDart(a,b,left,right) {
  const neighbors = [b,Math.min(2,left),Math.min(2,right)];
  if (a===0) return !neighbors.includes(2);
  if (a===2) return neighbors.includes(1) && !neighbors.includes(0);
  return neighbors.includes(2) && neighbors.includes(0) && !(left===3 && right===3);
}

function transitions(forbidFullFace) {
  const rows = Array.from({length:144},()=>[]);
  for (let a=0;a<3;a++) for (let b=0;b<3;b++)
  for (let x=0;x<4;x++) for (let y=0;y<4;y++) {
    const row = rows[encode(a,b,x,y)];
    for (let c=0;c<3;c++) for (let d=0;d<3;d++)
    for (let e=0;e<3;e++) for (let f=0;f<3;f++) {
      if (forbidFullFace && [a,b,c,d,e,f].every(t=>t===2)) continue;
      if (!validDart(a,b,x,flag(f,e)) || !validDart(b,a,y,flag(c,d))) continue;
      row.push([encode(c,d,flag(b,a),flag(e,f)),encode(e,f,flag(d,c),flag(a,b))]);
    }
  }
  return rows;
}

function table() {
  return Array.from({length:144},()=>new Int32Array(limit+1).fill(infinity));
}

function certificateTable(k) {
  limit=k;
  const forbidFullFace=false;
  const rows = transitions(forbidFullFace);
  let old = table();
  // The edge and its entire descendant half-tree are zero at depth zero.
  for (const x of [0,1]) for (const y of [0,1]) old[encode(0,0,x,y)][0]=0;
  for (let depth=1;depth<=100;depth++) {
    const next = table();
    let changes=0;
    for (let z=0;z<144;z++) {
      const pair=Math.floor(z/16),a=Math.floor(pair/3),b=pair%3;
      const high=Number(a===2)+Number(b===2);
      const low=Number(a===1)+Number(b===1);
      for (const [i,j] of rows[z]) {
        for (let u=0;u<=limit-high;u++) {
          if (old[i][u]===infinity) continue;
          for (let v=0;v<=limit-high-u;v++) {
            const cost=old[i][u]+old[j][v]+low;
            const k=high+u+v;
            if (cost<next[z][k]) next[z][k]=cost;
          }
        }
      }
      for (let k=0;k<=limit;k++) if(next[z][k]!==old[z][k]) changes++;
    }
    if (!changes) return next;
    old=next;
  }
  throw Error('No finite fixed point reached');
}


function symmetric(k){
 const D=certificateTable(k);const INF=1e7,E=Array(k+1).fill(INF),M=E.slice();
 const flag=(a,b)=>a===2&&b===2?3:a,z=(a,b,x,y)=>((a*3+b)*4+x)*4+y;
 function ok(a,b,u,v){const n=[b,Math.min(2,u),Math.min(2,v)];return a===0?!n.includes(2):a===2?n.includes(1)&&!n.includes(0):n.includes(2)&&n.includes(0)&&!(u===3&&v===3);}
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)for(let e=0;e<3;e++)for(let f=0;f<3;f++){const x=flag(f,e),y=flag(c,d),h=(a===2)+(b===2),lo=(a===1)+(b===1);
 if(!ok(a,b,x,x)||!ok(b,a,y,y))continue;const A=D[z(c,d,flag(b,a),flag(e,f))],B=D[z(e,f,flag(d,c),flag(a,b))];
 for(let i=0;i*2+h<=k;i++)for(let j=0;2*(i+j)+h<=k;j++){const q=2*(i+j)+h;E[q]=Math.min(E[q],2*(A[i]+B[j])+lo);}}
 for(let a=0;a<3;a++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)for(let e=0;e<3;e++)for(let f=0;f<3;f++){const h=2*(a===2),lo=2*(a===1);if(!ok(a,a,flag(c,d),flag(e,f)))continue;
 const A=D[z(c,d,flag(a,a),flag(d,c))],B=D[z(e,f,flag(a,a),flag(f,e))];
 for(let i=0;i*2+h<=k;i++)for(let j=0;2*(i+j)+h<=k;j++){const q=2*(i+j)+h;M[q]=Math.min(M[q],2*(A[i]+B[j])+lo);}}
 return {switchHalf:E,switchDarts:M,minimum:E.map((a,i)=>Math.min(a,M[i]))};
}
const result=symmetric(16);
const expected=[0,3,4,5,6,7,6,9,8,11,10,11,12,13,14,15,14];
if(String(result.minimum)!==String(expected))throw Error('Incorrect symmetric table');
console.log(JSON.stringify({minimum:result.minimum,edgeFixesDarts:result.switchHalf,edgeExchangesDarts:result.switchDarts},null,2));
