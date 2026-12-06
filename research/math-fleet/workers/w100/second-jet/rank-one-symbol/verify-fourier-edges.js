"use strict";

function checkFourierEdges() {
  const p=1009, mod=x=>(x%p+p)%p;
  const I=Array.from({length:p},(_,i)=>i).find(i=>mod(i*i)===p-1);
  function inv(x) {let n=p-2,r=1;for(;n;n=Math.floor(n/2),x=mod(x*x)){if(n%2)r=mod(r*x);}return r;}
  function rank(rows,width) {
    let next=0;
    for(let j=0;j<width;j++) {
      const h=rows.findIndex((row,i)=>i>=next&&row[j]!==0);
      if(h<0)continue;
      [rows[next],rows[h]]=[rows[h],rows[next]];
      const scale=inv(rows[next][j]);
      for(let k=j;k<width;k++)rows[next][k]=mod(rows[next][k]*scale);
      for(let i=next+1;i<rows.length;i++)if(rows[i][j]) {
        const value=rows[i][j];
        for(let k=j;k<width;k++)rows[i][k]=mod(rows[i][k]-value*rows[next][k]);
      }
      next++;
    }
    return next;
  }
  const dot=(x,y)=>mod(x.reduce((s,v,i)=>s+v*y[i],0));
  const add=(x,y)=>x.map((v,i)=>mod(v+y[i]));
  let seed=267739;
  const rnd=()=>{seed=48271*seed%2147483647;return seed%p;};
  let mixedFormulaChecks=0;
  function run(d,letters,frequency,secondFrequency,pure) {
    const axes=Array.from({length:d},(_,i)=>i);
    const indices=[];
    for(const i of axes)for(const j of axes.slice(i))for(const k of axes.slice(j))indices.push([i,j,k]);
    const names=new Map(indices.map((key,i)=>[key.join(),i]));
    const table=axes.map(i=>axes.map(j=>axes.map(k=>names.get([i,j,k].sort().join()))));
    const B=indices.map(([i,j,k])=>mod(letters.reduce((s,a)=>s+mod(a[i]*a[j])*a[k],0)));
    const basis=indices.map((_,j)=>indices.map((__,h)=>Number(j===h)));
    function product(T,x,y) {
      return table.map(m=>mod(m.reduce((sum,row,i)=>sum+x[i]*mod(row.reduce((s,k,j)=>s+y[j]*T[k],0)),0)));
    }
    function cross(C,D,f,v) {
      const F=product(C,v,v),G=product(D,v,v);
      const a=product(C,v,G),b=product(D,v,F);
      return axes.map(i=>mod(2*dot(f,v)*a[i]+5*dot(f,F)*G[i]-4*dot(f,v)*b[i]));
    }
    const rows=[];
    for(let trial=0;trial<70;trial++) {
      const v=axes.map(rnd);
      const cols=basis.map(D=>{
        const z=add(cross(B,D,secondFrequency,v),cross(D,B,frequency,v));
        if(pure) {
          const a=letters[0],A=dot(a,v),F=product(D,v,v),S=dot(a,F),J=product(D,v,a);
          const th=dot(frequency,v),et=dot(secondFrequency,v);
          const alternative=axes.map(i=>mod(A*mod(2*mod((et-2*th)*S)*a[i]
            +5*mod(dot(secondFrequency,a)*A)*F[i]+2*mod((th-2*et)*A)*J[i]
            +5*mod(dot(frequency,F)*A)*a[i])));
          if(z.some((x,i)=>x!==alternative[i]))throw Error('mixed Fourier identity');
          mixedFormulaChecks++;
        }
        return z;
      });
      for(const i of axes)rows.push(cols.map(col=>col[i]));
    }
    return {dimension:d,cubicCoordinates:indices.length,rank:rank(rows,indices.length)};
  }
  const cases=[
    run(3,[[1,I,0]],[0,0,1],[1,0,4],true),
    run(3,[[1,I,0]],[0,0,1],[0,1,-2],true),
    run(4,[[1,I,0,0]],[0,0,0,1],[1,1,2,0],true),
    run(5,[[1,I,0,0,0],[0,0,1,I,0],[1,I,1,I,0]],[0,0,0,0,1],[1,-2,0,1,0],false),
    run(3,[[1,I,0]],[0,0,1],[0,0,2],true)
  ];
  if(cases.slice(0,4).some(x=>x.rank!==x.cubicCoordinates))throw Error('nonorthogonal edge');
  if(cases[4].rank===cases[4].cubicCoordinates)throw Error('parallel control');
  return {prime:p,mixedFormulaChecks,cases};
}

console.log(JSON.stringify(checkFourierEdges(),null,2));
