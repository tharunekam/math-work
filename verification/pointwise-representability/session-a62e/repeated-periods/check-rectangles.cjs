"use strict";
// Integer stress test for all three choices of the column multiplier.
// This is finite evidence only. Run with node check-rectangles.cjs.
function test() {
  const check = (b,s) => { if (!b) throw Error(s); };
  const result = {scope:"finite examples, not a Lean receipt", cases:[]};
  for (const [L,M] of [[1,13],[2,26],[3,39]]) {
    const maxD=9*L;
    check(25n**BigInt(maxD)<=9n**BigInt(M+1), "threshold");
    check(25n**BigInt(maxD)>9n**BigInt(M), "previous power");
    let nfamily=0, offsets=0, admitted=0;
    for (let t=1;t<=4;t++) {
      const E=(M+1)*t;
      check(9*L*t<=3**(2*t+1),"width");
      const x=8n*9n**BigInt(E);
      for (let u=1;u<=12;u++) {
        if(u%4===0) continue;
        const [a,c]=[[0n,0n],[4n,4n],[4n,1n],[1n,1n]][u%4];
        const n=x+BigInt(u), out=new Set();
        let selected=0;
        for(let i=0;i<t;i++)for(let j=0;j<L*t;j++)
          for(let z=0;z<M;z++)for(let w=0;w<9;w++){
            const b=t+1+i*M+z,d=9*j+w;
            const r=n-a*9n**BigInt(b)-c*25n**BigInt(d);
            check(r>0n&&r%4n===1n&&b<=E&&d<9*L*t&&r<n,"bounds and parity");
            check(!out.has(r),"collision");
            out.add(r);
            const base=(n-c*25n**BigInt(w))%27n;
            const good=v=>v%3n!==0n || (v%9n===0n && v%27n!==0n);
            check(r%27n===base&&good(base)===good(r),"translated column");
            if(good(r))selected++;
          }
        check(out.size===M*9*L*t*t,"total");
        check(selected===(n%3n===1n?2:9)*L*M*t*t,"row supply with P=True");
        nfamily++; offsets+=out.size; admitted+=selected;
      }
    }
    result.cases.push({M,L,t:[1,2,3,4],inputs:nfamily,distinctOffsetsByInputSum:offsets,
      selectedPassingPrimeThreeByInputSum:admitted});
  }
  return result;
}
if(typeof module!=="undefined")module.exports={test};
if(typeof require==="function" && require.main===module)process.stdout.write(JSON.stringify(test(),null,2)+"\n");
