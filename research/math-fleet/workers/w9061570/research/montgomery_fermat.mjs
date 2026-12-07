function montgomeryFermat(row,previous,budgetMs) {
  const input={F:row.F,C:row.C,t:row.t,length:row.length,period:row.period};
  const power=10n**BigInt(row.length), d=BigInt(row.F-10), numerator=10n*BigInt(row.C)*power+1n;
  if(numerator%d!==0n)throw Error("nonintegral quotient");
  const n=numerator/d;
  if(n>=power||10n*n<power||n%2n===0n)throw Error("invalid quotient");
  const bits=(n-1n).toString(2),width=bits.length,R=1n<<BigInt(width),mask=R-1n;
  let inverse=1n, known=1;
  while(known<width){inverse=(inverse*(2n-n*inverse))&mask;known*=2;}
  if((n*inverse&mask)!==1n)throw Error("Montgomery inverse failure");
  const neg=(-inverse)&mask,shift=BigInt(width);
  const reduce=t=>{const m=(t*neg)&mask;let u=(t+m*n)>>shift;if(u>=n)u-=n;return u;};
  let count=0,value=R%n;
  if(previous){
    if(JSON.stringify(previous.input)!==JSON.stringify(input)||previous.total_bits!==bits.length ||
       previous.bits_completed<0||previous.bits_completed>bits.length)throw Error("checkpoint mismatch");
    count=previous.bits_completed;value=(BigInt(previous.residue)*R)%n;
  }
  const stop=Date.now()+budgetMs;
  while(count<bits.length){
    value=reduce(value*value);
    if(bits[count]==="1"){value+=value;if(value>=n)value-=n;}
    count++;
    if(count%64===0&&Date.now()>=stop)break;
  }
  const normalized=reduce(value),complete=count===bits.length;
  return {input,total_bits:bits.length,bits_completed:count,residue:String(normalized),
    complete,fermat_base:2,fermat_pass:complete?normalized===1n:null};
}

export default montgomeryFermat;
