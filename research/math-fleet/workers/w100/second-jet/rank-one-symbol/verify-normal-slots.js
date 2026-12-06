"use strict";

function verifyNormalSlots() {
  const prime = 1009;
  const mod = x => ((x % prime) + prime) % prime;
  function inverse(a) {
    let n = prime-2, result = 1;
    while (n) {
      if (n % 2) result = mod(result*a);
      a = mod(a*a);
      n = Math.floor(n/2);
    }
    return result;
  }
  function rank(rows, columns) {
    let next = 0;
    for (let col=0; col<columns; col++) {
      const pivot = rows.findIndex((row,i) => i>=next && row[col]!==0);
      if (pivot<0) continue;
      [rows[next], rows[pivot]] = [rows[pivot], rows[next]];
      const scale = inverse(rows[next][col]);
      for (let j=col; j<columns; j++) rows[next][j]=mod(rows[next][j]*scale);
      for (let i=next+1; i<rows.length; i++) {
        const multiple = rows[i][col];
        if (multiple) for (let j=col; j<columns; j++)
          rows[i][j]=mod(rows[i][j]-multiple*rows[next][j]);
      }
      next++;
    }
    return next;
  }
  function run(d, active, coefficients) {
    const axis = Array.from({length:d},(_,i)=>i);
    const cubicKeys = [];
    for (const i of axis) for (const j of axis.slice(i))
      for (const k of axis.slice(j)) cubicKeys.push([i,j,k]);
    const key = a => a.slice().sort((x,y)=>x-y).join(',');
    const index = new Map(cubicKeys.map((a,i)=>[key(a),i]));
    const table = axis.map(i=>axis.map(j=>axis.map(k=>index.get(key([i,j,k])))));
    const C = cubicKeys.map(a=>coefficients[key(a)]||0);
    function product(T,u,v) {
      return table.map(slice=>mod(slice.reduce((sum,row,j)=>sum+
        u[j]*row.reduce((part,k,l)=>part+v[l]*T[k],0),0)));
    }
    const basis = [];
    cubicKeys.forEach((indices,k) => {
      const D = cubicKeys.map((_,i)=>Number(i===k));
      for (const derivative of axis) {
        const grade = [derivative,...indices].filter(i=>i>=active).length;
        if (grade>=3) basis.push({D,derivative,grade});
      }
    });
    let seed=137; function random() { seed=(seed*48271)%2147483647; return seed%prime; }
    const rows=[];
    for(let sample=0;sample<70;sample++) {
      const v=axis.map(random), F=product(C,v,v);
      const columns=basis.map(({D,derivative:j})=>{
        const G=product(D,v,v), CG=product(C,v,G), DF=product(D,v,F);
        return axis.map(i=>mod(2*v[j]*CG[i]+5*F[j]*G[i]-4*v[j]*DF[i]));
      });
      for(const i of axis) rows.push(columns.map(column=>column[i]));
    }
    const free=basis.map((entry,i)=>entry.grade===4?i:-1).filter(i=>i>=0);
    if (!rows.every(row=>free.every(i=>row[i]===0))) throw Error('four-normal column');
    const measured=rank(rows,basis.length);
    if(measured!==basis.length-free.length) throw Error('three-normal rank');
    return {dimension:d,active,threeNormalColumns:measured,fourNormalFree:free.length};
  }
  return [
    run(3,2,{'0,0,0':1,'1,1,1':3}),
    run(4,2,{'0,0,0':1,'0,0,1':2,'0,1,1':-3,'1,1,1':4}),
    run(4,3,{'0,1,2':1}),
    run(5,3,{'0,0,0':3,'0,1,1':1,'0,2,2':1}),
    run(5,2,{'0,0,0':1,'0,1,1':-1})
  ];
}

console.log(JSON.stringify(verifyNormalSlots(),null,2));
