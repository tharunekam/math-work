export function independentPurePrefixAudit() {
  function prime(n){if(n<2)return false;for(let q=2;q*q<=n;q++)if(n%q===0)return false;return true;}
  function divisorsGcd(n) {
    const powers={};for(let q=2;q*q<=n;q++)while(n%q===0){powers[q]=(powers[q]||0)+1;n/=q;}
    if(n>1)powers[n]=(powers[n]||0)+1;
    let g=Math.abs((powers[2]||0)-(powers[5]||0));
    for(const [q,e] of Object.entries(powers))if(q!=="2"&&q!=="5"){
      let n=e;while(n){[g,n]=[n,g%n];}
    }
    return g;
  }
  function binarySquare(n){
    if(n<0n)return false;
    let a=0n,b=1n<<BigInt(Math.ceil(n.toString(2).length/2));
    if(b*b===n)return true;
    while(b-a>1n){const h=(a+b)/2n;if(h*h<=n)a=h;else b=h;}
    return a*a===n;
  }
  const counts={admissible_prefixes:0,digit_offsets:0,rational_squares:[],nonprimitive_norms:[]};
  for(let p=3;p<=220000;p+=2){
    if(p===5||!prime(p))continue;
    const q=BigInt(p);
    for(let a=2;q**BigInt(a-1)<=110000n*BigInt(a);a++){
      const C=BigInt(p)*10n**BigInt(String(a).length)+BigInt(a),P=q**BigInt(a);
      if(P<=100n*C||P>10000n*(C+1n))continue;
      counts.admissible_prefixes++;
      const g=divisorsGcd(Number(C));if(g!==1)counts.nonprimitive_norms.push({p,a,P:String(P),C:String(C),g});
      for(let k=0,H=1n;H<16n*P*P*C*C;k++,H*=10n){
        counts.digit_offsets++;
        if(binarySquare((P+100n)**2n*H*H-4n*P*P*C*H))counts.rational_squares.push([p,a,k]);
      }
    }
  }
  return counts;
}
