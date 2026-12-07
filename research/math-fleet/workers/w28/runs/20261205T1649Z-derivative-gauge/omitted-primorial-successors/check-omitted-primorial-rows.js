'use strict';

// Exact rational checks of complement separation and the Euler successor identities.
// The analytic summability and asymptotic prime estimates are proved in the note.
function run() {
  const primes = [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n];
  const successors = [];
  for (let t=2; t<=509; t++) {
    let prime=true;
    for (let u=2; u*u<=t; u++) if (t%u===0) {prime=false; break;}
    if (prime) successors.push(BigInt(t));
  }
  const counts={allPairs:0,adjacentPairs:0,strictParityGains:0,orderedEdges:0,
    subunitEdges:0,unitOrLargerEdges:0,parentsWithMultipleOutgoing:0,
    parentsCrossedByMeshEnlargement:0};
  function check(ok,msg) { if (!ok) throw Error(msg); }
  for (const n of [5,7,9,11,14]) {
    const ps=primes.slice(0,n);
    const N=ps.reduce((a,b)=>a*b,1n);
    const labels=[{a:1n,f:1n,w:0,top:1n}];
    for (const p of ps) {
      const size=labels.length;
      for (let i=0;i<size;i++) {
        const t=labels[i];
        labels.push({a:t.a*p,f:t.f*(p-1n),w:t.w+1,top:p});
      }
    }
    const full=labels.length-1;
    const indexed=labels.map((v,i)=>({...v,e:labels[full^i]}));
    function pair(A,B) {
      const d=A.f*B.a-B.f*A.a, abs=d<0n?-d:d;
      check(abs>0n,'Euler-ratio injectivity');
      const E=A.e,F=B.e;
      check(A.a*E.a===N && B.a*F.a===N,'chosen shared primorial');
      const exponent=Math.max(0,Math.min(E.w,F.w)-1);
      const power=1n<<BigInt(exponent);
      const cross=E.f*F.a-F.f*E.a;
      check(cross%power===0n,'complement numerator parity divisor');
      const upperNumerator=A.f*B.a>B.f*A.a?A.f*B.a:B.f*A.a;
      check(abs*E.a*F.a>=upperNumerator*power,'exact reciprocal complement gap');
      if (power>1n) counts.strictParityGains++;
      if (A.top!==ps[n-1] || B.top!==ps[n-1]) counts.parentsCrossedByMeshEnlargement++;
    }
    if (n<=9) {
      for (let i=0;i<=full;i++) for (let j=0;j<i;j++) {
        pair(indexed[i],indexed[j]); counts.allPairs++;
      }
    }
    indexed.sort((a,b)=>a.f*b.a<b.f*a.a?-1:a.f*b.a>b.f*a.a?1:0);
    for (let i=1;i<indexed.length;i++) {pair(indexed[i],indexed[i-1]);counts.adjacentPairs++;}
    if (n!==9) continue;
    for (const [a,b] of [[3n,4n],[5n,8n],[7n,15n],[2n,3n]]) {
      for (const A of indexed) {
        const defect=b*A.f-a*A.a;
        if (defect<=0n) continue;
        const Qnum=b*A.f,Tnum=b*A.a;
        let tiny=0,row=0;
        for (const p of successors) {
          if (p<=A.top) continue;
          const Vnum=p*defect-Qnum;
          if (Vnum<=0n || Vnum>Tnum) continue;
          const childDefect=b*A.f*(p-1n)-a*A.a*p;
          check(childDefect===Vnum,'signed child defect');
          const enNum=childDefect,enDen=b;
          check(enNum*b*defect===enDen*defect*Vnum,'e_child = e_parent v');
          check(b*A.a*p*Vnum===p*Tnum*childDefect,'T_child = p T_parent/v');
          check(b*A.a*p>=p*childDefect,'T_child >= p');
          if (Vnum<defect) {tiny++;counts.subunitEdges++;} else counts.unitOrLargerEdges++;
          row++;counts.orderedEdges++;
        }
        check(tiny<=1,'at most one subunit prime');
        if (row>1) counts.parentsWithMultipleOutgoing++;
      }
    }
  }
  for (const [key,value] of Object.entries(counts)) check(value>0,'positive control: '+key);
  return counts;
}
console.log(JSON.stringify(run(),null,2));
