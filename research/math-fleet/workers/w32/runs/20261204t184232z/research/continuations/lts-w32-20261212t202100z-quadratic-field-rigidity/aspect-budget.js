function aspectAudit(cases){
 function divisors(n){let ds=[];for(let i=1;i*i<=n;i++)if(n%i===0){ds.push(i);if(i*i!==n)ds.push(n/i)}return ds}
 function divisorSum(n){let s=0;for(let i=1;i<=n;i++)s+=Math.floor(n/i);return s}
 let rows=[];
 for(const r of cases){
   let {d,M,H}=r,L=2*M-1,n=M*H,W=divisors(d).filter(e=>e+d/e<=L),C=r.collisionPairs??r.exactPairs;
   let A=W.length*divisorSum(2*H)**2,B=0;
   // Fully integer cap from the complementary factor-side sum.
   for(const e of W)B+=divisorSum(Math.floor(L/e))*divisorSum(Math.floor(L*e/d));
   let windowCap=Math.min(A,B);
   if(C>windowCap)throw Error("aspect cap failed");
   let geomSquared=16*W.length**2*M*M*H*H/d*(1+Math.log(2*H))**2*(1+Math.log(2*M))**2;
   if(C*C>geomSquared+1e-8)throw Error("geometric envelope failed");
   rows.push({d,M,H,n,W:W.length,actualPairs:C,ordinateCap:A,abscissaCap:B,combinedCap:windowCap,geometricCap:Math.sqrt(geomSquared)});
 }
 return {kind:"actual collisions compared against two necessary upper caps; caps are not attained palettes",rows};
}
const fs=require('fs'),p=require('path');const read=n=>JSON.parse(fs.readFileSync(p.join(__dirname,n),'utf8'));console.log(JSON.stringify(aspectAudit([...read('ramified-rectangles-results.json').rows,...read('divisor-window-results.json').rows]),null,2));
