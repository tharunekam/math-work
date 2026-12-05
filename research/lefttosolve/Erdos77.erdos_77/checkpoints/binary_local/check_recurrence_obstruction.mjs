function active(n) {
  if (n <= 1) return 0;
  if (n === 2) return 1;
  let base = 3;
  while (4 * base <= n) base *= 4;
  return n <= 3 * base ? n - base / 3 : 8 * base / 3;
}

function evaluate() {
  const shift = 512, range = 1024, lowerRange = 192;
  const sequence = [1n, 2n];
  const h = (n) => {
    const t = active(n);
    while (sequence.length <= t) sequence.push(7n * sequence.at(-1) / 4n);
    return sequence[t];
  };
  const f = (a) => Math.max(0,a-3);
  const U = (a) => BigInt(Math.max(0,a-1)*Math.max(0,a-2))/2n;
  const T = (a,b) => {
    const d=Math.max(0,a-shift), e=Math.max(0,b-shift);
    return BigInt(a*b+(a-1)*(b-1)+1+(b-1)*f(a)+(a-1)*f(b)) +
      U(a)*U(b) + BigInt(d*e)**2n*h(Math.min(d,e));
  };
  const counts={axes:0,symmetry:0,monotonicity:0,pascal:0,binomial_upper:0,
    additive_small:0,additive_at_scales:0,cross_parameter_doubling:0,active_doubling:0};
  const vals=Array.from({length:range+1},()=>[]);
  for(let a=1;a<=range;a++) {
    let binomial=1n;
    for(let b=1;b<=range;b++) {
      binomial=binomial*BigInt(a+b)/BigInt(b);
      const v=T(a,b); vals[a][b]=v;
      if(a===1) {if(v!==BigInt(b+1))throw Error('axis');counts.axes++;}
      if(a>b) {if(v!==vals[b][a])throw Error('symmetry');counts.symmetry++;}
      if(a>1) {if(v<vals[a-1][b])throw Error('monotonicity');counts.monotonicity++;}
      if(a>1 && b>1) {if(v>vals[a-1][b]+vals[a][b-1])throw Error('Pascal');counts.pascal++;}
      if(v>binomial)throw Error('binomial');counts.binomial_upper++;
      if(a%2===0 && b>=4) {
        if(v<4n*vals[a/2][b-1]-3n)throw Error('doubling'); counts.cross_parameter_doubling++;
        if(a/2>shift && b-1>shift)counts.active_doubling++;
      }
    }
  }
  const bonus=(a,c,b)=>b>=4 || (a>=2 && c>=2) ? b-1:b-2;
  for(let b=2;b<=lowerRange;b++)for(let a=1;a<lowerRange;a++)for(let c=1;a+c<=lowerRange;c++){
    if(vals[a+c][b]<vals[a][b]+vals[c][b]+BigInt(bonus(a,c,b)))throw Error('additive');
    counts.additive_small++;
  }
  const critical=[1,2,3,4,7,8,16,192,510,511,512,513,514,516,520,521,527,528,536,560,608,800,1024,1536,2048];
  for(const a of critical)for(const b of critical)for(const c of critical){
    if(b>=2){if(T(a+c,b)<T(a,b)+T(c,b)+BigInt(bonus(a,c,b)))throw Error('large additive');counts.additive_at_scales++;}
    if(b>=4 && c===1 && a>shift && b-1>shift){
      if(T(2*a,b)<4n*T(a,b-1)-3n)throw Error('active doubling');counts.active_doubling++;
    }
  }
  const decimalLog=(v)=>{const s=v.toString();return Math.log(Number(s.slice(0,15)))+(s.length-Math.min(15,s.length))*Math.log(10);};
  const subsequences=[];
  for(let base=3;base<=12288;base*=4)for(const d of [base,3*base]) {
    const n=d+shift,v=T(n,n);
    subsequences.push({n,unshifted_index:d,active:active(d),integer_digits:v.toString().length,approximate_root:Math.exp(decimalLog(v)/n)});
  }
  const smallDiagonal=Array.from({length:15},(_,i)=>{const d=i+1;
    return [d,Number(BigInt(d)**4n*h(d)-2n*BigInt((d-1)*d)**2n*h(d-1))];});
  return {shift,range,lower_range:lowerRange,checks:counts,small_diagonal_defects:smallDiagonal,
    subsequences,analytic_root_limits:[(7/4)**(2/3),(7/4)**(8/9)],
    scope:'Integer surrogate for R(a+1,b+1). All comparisons and recurrence calculations use exact BigInt arithmetic. Only displayed root approximations are floating-point.'};
}

console.log(JSON.stringify(evaluate(),null,2));
