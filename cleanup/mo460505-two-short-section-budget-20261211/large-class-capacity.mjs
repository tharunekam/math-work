// Exact arithmetic regression for LARGE-CLASS-CAPACITY.md.
// No claim of geometric realizability.
import assert from 'node:assert/strict';
let overlap = {};
for (const E of [1,2]) {
  let rows=[];
  for(let U=0;U<=E+3;U++) for(let u=0;u<=U;u++) for(let v=0;v<=U;v++)
  for(let o=0;o<=Math.min(1,u,v);o++) for(let a=0;a<=E;a++) for(let b=0;b<=E;b++)
    if(u+v-o<=U && u+a>=5 && v+b>=5) rows.push([U,u,v,o,a,b]);
  if(E===1) assert.equal(rows.length,0);
  else assert.deepEqual(rows,[[5,3,3,1,2,2]]);
  overlap[E]=rows;
}
let saturationRows=0, bad=[];
for(let U=0;U<=4;U++) for(let X=0;3*U+2*X<=22;X++)
for(let b=0;b<=3;b++) {
  if(U===4 && (b!==2 || X>4)) continue;
  saturationRows++;
  const L=123+9*U+3*X+3*b-180;
  if(L>=0 && L%9===0) bad.push([U,X,b,L]);
}
assert.equal(bad.length,0);
let results={};
for(const q of [85,86]){
  let maxima=[-1,-1], witnesses=[null,null], rows=0;
  for(let n4=0;n4<=1;n4++) for(let n3=0;3*n3+4*n4<=45;n3++)
  for(let n2=0;2*n2+3*n3+4*n4<=45;n2++){
    const n1=45-4*n4-3*n3-2*n2;
    if(n4===1 && n3>(q===86?5:6)) continue;
    if(q===86 && n4===0 && n1+n2===0) continue;
    const D=n2+3*n3+6*n4;
    rows++;
    if(D>maxima[n4]){maxima[n4]=D;witnesses[n4]=[n1,n2,n3,n4];}
  }
  assert.deepEqual(maxima,q===86?[43,34]:[45,35]);
  results[q]={rows,maxima,witnesses};
}
console.log(JSON.stringify({overlap,saturationRows,bad,results},null,2));
