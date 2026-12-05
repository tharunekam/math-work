// Reproduce exact conductor-localization sanity checks with Node.js.
function runAudit() {
  // Integer-only verification of the conductor localization lemma.
  let tested=0,zero=0,cancellation=0,composite=0,nearby=0;
  function check(b,s,H,D,E,es,hs) {
    const B=BigInt(b), q=B**BigInt(E);
    let numerator=0n;
    for(let i=0;i<es.length;i++) numerator+=BigInt(hs[i])*B**BigInt(E-es[i]);
    let r=(numerator%q+q)%q;
    tested++;
    if(r===0n){zero++;return}
    let ell=E;
    while(r%B===0n){r/=B;ell--}
    if(!es.some(e=>Math.abs(e-ell)<=s*D))throw Error(JSON.stringify({b,s,H,D,E,es,hs,ell}));
    let top=es.length-1;
    while(top>0&&es[top]-es[top-1]<D)top--;
    let cn=0n;
    for(let i=top;i<es.length;i++)cn+=BigInt(hs[i])*B**BigInt(E-es[i]);
    if(cn===0n)cancellation++;
    if([4,6,8,9,10].includes(b))composite++;
    if(es.some((e,i)=>i>0&&e-es[i-1]<D))nearby++;
  }
  function enumerate(b,s,H,width) {
    let D=1;while(b**D<=s*H)D++;
    const E=D+width;
    function exps(es,hs,next) {
      if(es.length)check(b,s,H,D,E,es,hs);
      if(es.length===s)return;
      for(let e=next;e<=E;e++)for(let h=-H;h<=H;h++)if(h)exps([...es,e],[...hs,h],e+1);
    }
    exps([],[],D+1);
  }
  for(const b of [2,3,4,5,6,8,9,10])for(const H of [1,2,3])enumerate(b,3,H,7);
  let seed=123456789;
  function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
  for(let k=0;k<50000;k++){
    const b=2+rnd(9),s=2+rnd(8),H=1+rnd(30);
    let D=1;while(b**D<=s*H)D++;
    const E=D+60,es=[];
    while(es.length<s){const e=D+1+rnd(60);if(!es.includes(e))es.push(e)}
    es.sort((a,b)=>a-b);
    const hs=es.map(()=>{let h=1+rnd(H);return rnd(2)?h:-h});
    check(b,s,H,D,E,es,hs);
  }
  // Targeted cancellation: largest cluster is zero, lower one survives.
  for(const b of [2,3,4,5,6,8,9,10]) {
    const s=3,H=b;let D=1;while(b**D<=s*H)D++;
    check(b,s,H,D,4*D+4,[D+1,3*D+1,3*D+2],[1,1,-b]);
  }
  return {tested,zero,cancellation,composite,nearby};
}
console.log(JSON.stringify(runAudit(),null,2));
