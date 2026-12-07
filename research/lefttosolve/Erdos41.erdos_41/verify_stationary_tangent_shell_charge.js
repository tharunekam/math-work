'use strict';
// Run with node verify_stationary_tangent_shell_charge.js
// The compactness, critical-energy and logarithmic-density conclusions are proved analytically.
function demand(b,m){ if (!b) throw Error(m); }
function ordinaryB3(a) {
  const sums=new Set();
  for (let i=0;i<a.length;i++) for (let j=0;j<=i;j++) for (let k=0;k<=j;k++) {
    const t=a[i]+a[j]+a[k];
    if (sums.has(t)) return false;
    sums.add(t);
  }
  return true;
}
const A=[0];
for (let t=1; A.length<24; ++t) if (ordinaryB3([...A,t])) A.push(t);
let parents=0, scaleTests=0, chargedTriples=0, highestMultiplicity=0;
for (let run=0;run<28;run++) {
  const sites=A.filter((a,i) => ((i*17+run*13)%31)>=run%10).map(a => (1+run%4)*a+run);
  demand(ordinaryB3(sites), 'actual B3 parent'); parents++;
  const proper=[];
  const counts=new Map();
  for (const x of sites) for (const y of sites) for (const z of sites) if (z!==x && z!==y) {
    const u=x+y-z, n=(counts.get(u)||0)+1;
    demand(n<=2, 'proper signed output exceeded two');
    highestMultiplicity=Math.max(highestMultiplicity,n);
    counts.set(u,n); proper.push([y,u]);
  }
  for (let R=1; R<=8192; R*=2) {
    let shellTotal=0;
    for (let H=R; H<=sites[sites.length-1]; H*=2) {
      const charge=proper.filter(([y,u]) => y>=H && y<2*H && Math.abs(u)<=R).length;
      shellTotal+=charge;
    }
    const direct=proper.filter(([y,u]) => y>=R && Math.abs(u)<=R).length;
    demand(shellTotal===direct, 'dyadic shells failed to partition');
    demand(direct<=2*(2*R+1), 'union exceeded signed mesh capacity');
    chargedTriples+=direct; scaleTests++;
  }
}
console.log(JSON.stringify({parents, scaleTests, chargedTriples, highestMultiplicity}));