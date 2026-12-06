function reflectedWheelAudit() {
  function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
  function check(m){
    const half=m/2;if(!Number.isInteger(half)||half<3||half%2!==1)throw Error("outside hypotheses");
    const d=new Uint16Array(m);
    let first=-1,last=-1,units=0;
    for(let a=1;a<m;a+=2)if(gcd(a,half)===1){
      if(first<0)first=a;
      else {if(a-last>65535)throw Error("gap overflow");d[last]=a-last;}
      units++;last=a;
    }
    d[last]=first+m-last;
    const hist={},fixed={},bad=[];
    for(let a=1;a<m;a+=2)if(d[a]){
      const width=d[a],reflected=(m-(a+width)%m)%m;
      if(d[reflected]!==width)bad.push([a,width,reflected,d[reflected]]);
      hist[width]=(hist[width]??0)+1;
      if(a===reflected)fixed[width]=(fixed[width]??0)+1;
    }
    if(bad.length||Object.keys(fixed).length!==2||fixed[2]!==1||fixed[4]!==1)throw Error("unexpected reflection orbit");
    for(const [width,count] of Object.entries(hist))if(count%2!==Number(+width===2||+width===4))throw Error("histogram parity");
    return {modulus:m,units,maximum_gap:Math.max(...Object.keys(hist).map(Number)),maximum_multiplicity:hist[Math.max(...Object.keys(hist).map(Number))],self_reflecting:fixed};
  }
  let checked=0,total=0;
  for(let h=3;h<=999;h+=2){const a=check(2*h);checked++;total+=a.units;}
  let m=2;const rows=[];
  for(const p of [3,5,7,11,13,17,19]){m*=p;rows.push({...check(m),cutoff:p});}
  return {description:"All cyclic gaps between successive reduced residues were matched with their reflected gap. Exactly the gap of width two around zero and the gap of width four around half the modulus were fixed.",odd_halves_through_999:checked,small_unit_gaps:total,primorials:rows};
}

function liftedWheelAudit() {
  const smallPrimes=[2,3,5,7,11,13,17,19], m=smallPrimes.reduce((a,p)=>a*p,1);
  const count=smallPrimes.reduce((a,p)=>a*(p-1),1);const roots=new Uint32Array(count);
  let used=0;for(let n=1;n<m;n+=2){if(smallPrimes.slice(1).every(p=>n%p))roots[used++]=n;}
  if(used!==count)throw Error("incomplete base period");
  const p=23, big=m*p; let pos=0, rev=count*p-1, last=0, first=0, units=0, reflected=0;
  const hist={},fixed={};
  function site(i){return Math.floor(i/count)*m+roots[i%count];}
  function gap(a,d){hist[d]=(hist[d]??0)+1;if((2*a+d)%big===0){fixed[d]=(fixed[d]??0)+1;}}
  for(;pos<count*p;pos++){const a=site(pos);if(a%p===0)continue;
    while(rev>=0&&site(rev)%p===0)rev--;if(rev<0)throw Error("reverse ended early");
    const b=site(rev--);if(a+b!==big)throw Error("opposite units failed");reflected++;
    if(units)gap(last,a-last);else first=a;
    last=a;units++;
  }
  while(rev>=0&&site(rev)%p===0)rev--;
  if(rev!==-1||units!==(p-1)*count||first!==1||last!==big-1)throw Error("endpoints");
  gap(last,first+big-last);
  if(Object.keys(fixed).length!==2||fixed[2]!==1||fixed[4]!==1)throw Error("fixed gaps");
  for(const [width,n] of Object.entries(hist))if(n%2!==Number(+width===2||+width===4))throw Error("parity");
  return {cutoff:p,modulus:big,units,opposite_unit_pairs_checked:reflected,maximum_gap:Math.max(...Object.keys(hist).map(Number)),histogram:hist,self_reflecting:fixed};
}

console.log(JSON.stringify({direct: reflectedWheelAudit(), lifted: liftedWheelAudit()}, null, 2));
