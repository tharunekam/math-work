function audit() {
  const gamma=0.5772156649015329, A=1/Math.log(2), C=1-gamma/Math.log(2);
  const rows=[];
  for(const bits of [4,6,8,10,12,14]){
    const t=2**(-bits), l=Math.log(1/t), limit=Math.ceil(35/t);
    let loss=0,raw=0,mass=0;
    for(let k=1;k<=limit;++k){
      const p=Math.log1p(1/(k*(k+2)))/Math.log(2), w=t*(k+1);
      loss+=p*(-Math.expm1(-w)); raw+=p*(k+1)*Math.exp(-w);mass+=p;
    }
    // Beyond this cutoff, 1−exp(−t(k+1)) differs from 1 by at most exp(−35).
    loss+=Math.log1p(1/(limit+1))/Math.log(2);
    if(Math.abs(mass+Math.log1p(1/(limit+1))/Math.log(2)-1)>1e-11) throw Error('Gauss mass');
    rows.push({bits,lossConstant:Number((loss/t-A*l).toFixed(9)),costConstant:Number((raw-A*(l-1)).toFixed(9))});
  }
  if(Math.abs(rows.at(-1).lossConstant-C)>.001||Math.abs(rows.at(-1).costConstant-C)>.002)throw Error('uniform expansion numeric check');
  return {rows,limitConstant:C,typicalFactor:6/Math.PI**2,typicalReciprocalMarkedCutoff:24/Math.PI**2,spectrumDeficitConstant:12*Math.exp(-1-gamma)/Math.PI**2};
}
console.log(JSON.stringify(audit(),null,2));
