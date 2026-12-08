'use strict';
function checkBox() {
  let tested=0;
  const units=[];
  for(let c=-12;c<=12;c++) for(let k=-8;k<=8;k++) for(let l=-25;l<=25;l++) {
    const b=2*c+k,a=5*c+b+l;
    const aa=BigInt(a),bb=BigInt(b),cc=BigInt(c);
    const matrix=[[aa,18n*cc,18n*bb],[bb,aa-3n*cc,18n*cc-3n*bb],[cc,bb,aa-3n*cc]];
    const [x,y,z]=matrix;
    const norm=x[0]*(y[1]*z[2]-y[2]*z[1])-x[1]*(y[0]*z[2]-y[2]*z[0])+x[2]*(y[0]*z[1]-y[1]*z[0]);
    if(norm===1n)units.push([a,b,c]);
    tested++;
  }
  if(tested!==21675||JSON.stringify(units)!=='[[1,0,0]]')throw Error('box mismatch');
  return {tested,norm_one:units};
}
if(typeof module!=='undefined'&&require.main===module) console.log(JSON.stringify(checkBox()));
