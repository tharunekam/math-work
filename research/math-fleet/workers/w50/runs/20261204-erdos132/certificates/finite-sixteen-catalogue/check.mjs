// Node 18+, no dependencies. Use the JSON next to the script as the shape source.
import {readFileSync} from 'node:fs';
const input = JSON.parse(readFileSync(new URL('./lattice-shapes.json', import.meta.url), 'utf8'));
function auditLattice({H,E1,E2,F,eleven,twelve}) {
  function profile(s) {
    if (new Set(s.map(x=>x.join(','))).size !== s.length) throw Error('repeated site');
    const counts = new Map();
    for (let i=0;i<s.length;i++) for (let j=0;j<i;j++) {
      const a=s[i][0]-s[j][0], b=s[i][1]-s[j][1];
      const norm=a*a+a*b+b*b;
      counts.set(norm,(counts.get(norm)||0)+1);
    }
    const frequencies=[...counts.values()].sort((a,b)=>a-b);
    return {sites:s.length, labels:frequencies.length, frequencies,
      rare:frequencies.filter(f=>f<=s.length).length, peak:frequencies.at(-1)};
  }
  const minusOne=s=>s.map((_,i)=>s.filter((_,j)=>i!==j));
  const target15=[F,...minusOne(E1),...minusOne(E2)].map(profile);
  const short=eleven.map(profile);
  if (new Set(short.map(x=>x.frequencies.join(','))).size!==3) throw Error('11-site classes not distinguished');
  const direct=[...short,profile(twelve),profile(H),...target15,profile(E1),profile(E2)];
  for(const a of direct) if(a.rare<2) throw Error('low rare count');
  if(short.some(x=>x.peak<=13)||profile(H).peak<=15||target15.some(x=>x.peak<=17))
    throw Error('core compatible with saturated even extension');
  return {
    source:'hexagon:2610.00534v3, Theorems 1, 16 and 28; Wei (2011)',
    eleven:short, twelve:profile(twelve), thirteen:profile(H),
    fifteen:{markedRepresentatives:target15.length, minRare:Math.min(...target15.map(x=>x.rare)),
      minPeak:Math.min(...target15.map(x=>x.peak)),maxPeak:Math.max(...target15.map(x=>x.peak))},
    sixteen:[profile(E1),profile(E2)], directNamedCases:direct.length
  };
}
console.log(JSON.stringify(auditLattice(input), null, 2));
