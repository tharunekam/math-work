"use strict";

function checkCharacterCoefficients() {
  const dimensions=[2,3,4];
  let leading=0, second=0, coefficients=0;
  const xorshift=(()=>{
    let value=12495363;
    return ()=>{value^=value<<13;value^=value>>>17;value^=value<<5;return (value>>>0)%7-3;};
  })();
  function tuples(d) {
    const list=[];
    for(let i=0;i<d;i++)for(let j=i;j<d;j++)for(let k=j;k<d;k++)list.push([i,j,k]);
    return list;
  }
  function dot(a,b) {return a.reduce((sum,value,i)=>sum+value*b[i],0);}
  function combine(a,b,scale=1) {return a.map((v,i)=>v+scale*b[i]);}
  for(const dimension of dimensions) {
    const axes=Array.from({length:dimension},(_,i)=>i);
    const basis=tuples(dimension);
    const cubicIndex=new Map(basis.map((triple,i)=>[triple.join(),i]));
    const coord=axes.map(i=>axes.map(j=>axes.map(k=>cubicIndex.get([i,j,k].sort().join()))));
    const product=(coef,u,v)=>coord.map(slice=>slice.reduce((sum,row,i)=>sum+u[i]*dot(row.map(j=>coef[j]),v),0));
    function quartic(C,D,frequency,v) {
      const F=product(C,v,v), G=product(D,v,v);
      const first=product(C,v,G), third=product(D,v,F);
      return axes.map(i=>2*dot(frequency,v)*first[i]+5*dot(frequency,F)*G[i]-4*dot(frequency,v)*third[i]);
    }
    for(let sample=0;sample<12;sample++) {
      let A=basis.map(xorshift), xi=axes.map(xorshift);
      A[0] ||= 1; xi[0] ||= 1;
      const base=basis.map((triple,i)=>triple[2]===0?A[i]:0);
      const mode=basis.map((triple,i)=>triple[0]>0?A[i]:0);
      const normal=xi.map((v,i)=>i===0?0:v);normal[1] ||= 1;
      mode[mode.length-1] ||= 1;
      const high=basis.map(xorshift), zeros=axes.map(()=>0);
      let selfFound=false, obstructionFound=false;
      for(let trial=0;trial<48;trial++) {
        const v=axes.map(xorshift), n=v.slice();n[0]=0;
        selfFound ||= quartic(A,A,xi,v).some(value=>value!==0);
        const linear=quartic(base,mode,normal,v);
        if(linear.some(Boolean))throw Error('first radical frequency');
        const self=quartic(mode,mode,normal,n);
        const correction=quartic(base,high,normal.map(z=>2*z),n);
        if(correction.some(Boolean))throw Error('second frequency base restriction');
        obstructionFound ||= self.some(Boolean);
        // Independently expand the value C(z)=base+mode*z+high*z² and the
        // Euler derivative z C'(z), then compare against direct evaluation.
        const modes=[base,mode,high], polynomial=Array.from({length:5},()=>zeros.slice());
        for(let i=0;i<=2;i++)for(let j=0;j<=2;j++) {
          const term=quartic(modes[i],modes[j],normal.map(f=>j*f),v);
          polynomial[i+j]=combine(polynomial[i+j],term);
        }
        for(const z of [-2,1,3]) {
          const value=combine(combine(base,mode,z),high,z*z);
          const derivative=combine(mode.map(a=>z*a),high,2*z*z);
          const left=quartic(value,derivative,normal,v);
          const right=polynomial.reduce((acc,row,j)=>combine(acc,row,z**j),zeros);
          if(left.some((a,i)=>a!==right[i]))throw Error('frequency convolution');
          coefficients++;
        }
      }
      if(!selfFound||!obstructionFound)throw Error('missing required witness');
      leading++;second++;
    }
  }
  // Complex harmonic extremal coefficients, realized over F_1009 with I²=-1.
  const prime=1009, mod=x=>(x%prime+prime)%prime;
  const rootI=Array.from({length:prime},(_,j)=>j).find(j=>mod(j*j)===prime-1);
  const a=[1,rootI,0], frequency=[0,0,1];
  const scalar=(x,y)=>mod(x.reduce((sum,c,i)=>sum+c*y[i],0));
  const mult=(x,y)=>a.map(c=>mod(c*scalar(a,x)*scalar(a,y)));
  let nullCubicChecks=0;
  for(let j=0;j<41;j++) {
    const v=[j,2*j+1,j*j-3], w=[3*j-4,j*j+1,j+7];
    const F=mult(v,v), L3=mult(v,mult(v,mult(v,w)));
    if(scalar(frequency,F)||mult(v,F).some(Boolean)||L3.some(Boolean))throw Error('complex cubic');
    nullCubicChecks++;
  }
  return {dimensions,nullCubicChecks,selfSymbolWitnesses:leading,secondFrequencyRadicalWitnesses:second,convolutionIdentities:coefficients};
}

console.log(JSON.stringify(checkCharacterCoefficients(),null,2));
