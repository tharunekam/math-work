export function independentOrderScan(order, factors) {
  const rep=10n**BigInt(order)-1n;
  const data=Object.entries(factors).map(([p,e])=>[BigInt(p),e]);
  if(data.reduce((x,[p,e])=>x*p**BigInt(e),1n)!==rep)throw Error("incomplete product");
  const lower=[];
  for(let p=2;p<=order;p++)if(order%p===0&&Array.from({length:Math.max(0,Math.floor(Math.sqrt(p))-1)},(_,j)=>j+2).every(x=>p%x))lower.push(10n**BigInt(order/p)-1n);
  const out={period:order,all_divisors:0,exact_denominators:0,width_candidates:0,relaxed_matches:[]};
  function parse(rem, word, start, last) {
    if(start===word.length)return rem===1n?[]:null;
    if(word[start]==="0")return null;
    const max=rem.toString(2).length;
    let p=0n;
    for(let j=start;j<word.length-1;j++){
      p=p*10n+BigInt(word.charCodeAt(j)-48);
      if(p>rem)break;
      if(p<2n||p<=last||rem%p!==0n||word[j+1]==="0")continue;
      let e=0;
      for(let k=j+1;k<word.length;k++){
        e=e*10+word.charCodeAt(k)-48;
        if(e>max)break;
        const d=p**BigInt(e);
        if(d>rem)break;
        if(rem%d||rem/d%p===0n)continue;
        const v=parse(rem/d,word,k+1,p);
        if(v!==null)return [[String(p),e],...v];
      }
    }
    return null;
  }
  function visit(i,d) {
    if(i<data.length){
      const [p,e]=data[i];
      for(let j=0;j<=e;j++,d*=p)visit(i+1,d);
      return;
    }
    out.all_divisors++;
    if(d<100n||lower.some(x=>x%d===0n))return;
    out.exact_denominators++;
    let inv=0n;
    for(let u=1n;u<10n;u++)if((u*d+1n)%10n===0n){inv=(u*d+1n)/10n;break;}
    if(!inv||10n*inv%d!==1n)throw Error("residue unit inverse");
    let pow=inv;
    for(let L=1;L<=order;L++){
      pow=pow*inv%d;
      const c=d-pow;
      if(10n*c>=d||100n*c<d)continue;
      out.width_candidates++;
      const pairs=parse(d+10n,c.toString(),0,0n);
      if(pairs!==null)out.relaxed_matches.push({F:String(d+10n),C:String(c),L,pairs});
    }
  }
  visit(0,1n);
  return out;
}