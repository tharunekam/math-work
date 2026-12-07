"use strict";
function audit(){
  "use strict";
  const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return a<0n?-a:a;};
  const mod=(a,q)=>((a%q)+q)%q;
  function egcd(a,b){if(!b)return [a,1n,0n];const [g,x,y]=egcd(b,a%b);return [g,y,x-a/b*y];}
  const inv=(a,q)=>{const [g,x]=egcd(a,q);if(g!==1n)throw Error("not primitive");return mod(x,q);};
  const divisors=n=>{const out=[];for(let j=1;j*j<=n;j++)if(n%j===0){out.push(j);if(j*j!==n)out.push(n/j);}return out;};
  const assert=(v,msg)=>{if(!v)throw Error(msg);};
  let seed=0x711aff1;
  const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
  const count={affineEnvelopes:0,dyadicBands:0,gcdPairChecks:0,divisibilityChecks:0,rowGcdSquareChecks:0,endpointChecks:0,momentExpansions:0,compressionCases:0,compressionRows:0,cutChecks:0,liftChecks:0,hugeOffsetCases:0,negativeControls:0,failures:0};
  for(let t=0;t<240;t++){
    const M=2+rnd(45), b=1+rnd(40);let a=1+rnd(1200);
    while(gcd(BigInt(a),BigInt(b))!==1n)a++;
    const E=Array.from({length:M},(_,i)=>a+b*i);
    const bands=new Map();
    for(const e of E){let X=1;while(X<e)X*=2;if(!bands.has(X))bands.set(X,[]);bands.get(X).push(e);}
    count.affineEnvelopes++;
    for(const [X,rows] of bands){
      const W=rows.length, divs=rows.map(divisors), L=2*(2+rnd(12));
      const allDiv=[...new Set(divs.flat())].sort((a,b)=>a-b);
      const freq=new Map(allDiv.map(h=>[h,rows.filter(e=>e%h===0).length]));
      for(const [h,c] of freq){assert(c*h<=W+h,"divisor frequency");count.divisibilityChecks++;}
      let denom=1n;
      for(const e of rows)denom=denom/gcd(denom,BigInt(e))*BigInt(e);
      let moment=0n;
      for(let i=0;i<W;i++){
        const e=rows[i], sig=divs[i].reduce((x,y)=>x+BigInt(y),0n);
        moment+=(denom/BigInt(e)*sig)**2n;
        let gsum=0n;
        for(let j=0;j<W;j++){
          const f=rows[j], h=gcd(BigInt(e),BigInt(f));
          if(i!==j){
            assert(BigInt(Math.abs(i-j))%h===0n,"gcd index gap");
            gsum+=h*h;count.gcdPairChecks++;
          }
          const weighted=divs[i].filter(c=>c<=4*L).reduce((s,c)=>s+BigInt(e/c)*gcd(BigInt(c),BigInt(f)),0n);
          const rhs=sig*BigInt(divisors(Number(h)).length);
          assert(weighted<=rhs,"complementary divisor majorant");
          if(i===j)assert(weighted<=BigInt(e*4*L),"diagonal cutoff");
          count.endpointChecks++;
        }
        assert(gsum<=2n*BigInt(W)*sig,"row gcd-square majorant");
        count.rowGcdSquareChecks++;
      }
      // Expand the second moment by ordered pairs of divisors; denominators
      // divide denom and all arithmetic is exact.
      let expanded=0n;
      for(const d of allDiv)for(const h of allDiv){
        const l=d*h/Number(gcd(BigInt(d),BigInt(h)));
        const c=rows.filter(e=>e%l===0).length;
        if(!c)continue;
        assert(c*l<=W+l,"lcm frequency");
        expanded+=BigInt(c)*(denom/BigInt(d))*(denom/BigInt(h));
      }
      assert(moment===expanded,"divisor moment expansion");
      count.momentExpansions++;
      count.dyadicBands++;
    }
  }
  for(let t=0;t<96;t++){
    const M=2+rnd(17), L=2+rnd(7), b=BigInt(1+rnd(30));
    const huge=t%4===0;
    let a=BigInt(2*(L-1)*M+1+rnd(200));
    if(huge){a+=10n**50n;count.hugeOffsetCases++;}
    while(gcd(a,b)!==1n)a++;
    const Q=a+b*BigInt(M), v=inv(b,Q);
    const data=[];
    const U=new Set();
    for(let i=0;i<M;i++){
      const d=a+b*BigInt(i), h=BigInt(M-i);
      const start=(huge? -(10n**85n):0n)+BigInt(rnd(2000)-1000);
      const row=Array.from({length:L},(_,j)=>start+BigInt(j)*d);
      row.forEach(x=>U.add(x.toString()));
      const proj=row.map(x=>mod(v*x,Q)).reverse();
      assert(proj.every((x,j)=>x===mod(proj[0]+BigInt(j)*h,Q)),"compressed direction");
      data.push({h,proj});
      count.compressionRows++;
    }
    const compressed=new Set([...U].map(x=>mod(v*BigInt(x),Q).toString()));
    assert(compressed.size<=U.size,"projection cardinality");
    for(const {h,proj} of data){
      const arc=BigInt(L-1)*h;
      assert(2n*arc<=Q,"short arc condition");
      const start=proj[0];
      const check=c=>{
        const lift=proj.map(x=>mod(x-c,Q));
        const good=lift[0]+arc<Q;
        const diff=lift.every((x,j)=>x===lift[0]+BigInt(j)*h);
        assert(good===diff,"cut criterion");
        assert(lift.every(x=>x>=0n&&x<Q),"representatives");
        count.cutChecks++;
        if(good)count.liftChecks+=L;
        return good;
      };
      if(!huge){
        let good=0n;
        for(let c=0n;c<Q;c++)if(check(c))good++;
        assert(good===Q-arc,"exact cut enumeration");
      }else{
        for(const c of [0n,Q-1n,start,mod(start+1n,Q),mod(start+arc,Q),mod(start+arc+1n,Q),mod(start-1n,Q)])check(c);
      }
    }
    count.compressionCases++;
  }
  assert(gcd(6n,10n)>1n,"nonprimitive control");
  count.negativeControls++;
  let rejected=false;try{inv(4n,10n);}catch{rejected=true;}
  assert(rejected,"nonunit compression control");count.negativeControls++;
  const q=6n,h=3n,proj=[0n,3n,0n];
  assert(new Set(proj.map(String)).size<proj.length && 2n*h>=q,"long arc repetition control");
  count.negativeControls++;
  return {seed:"0x711aff1",...count,scope:"Exact finite arithmetic checks only; no Lean or stock verdict. Moment t=2 replay; higher fixed moments and asymptotic inequalities are written proofs."};
}
console.log(JSON.stringify(audit(),null,2));
