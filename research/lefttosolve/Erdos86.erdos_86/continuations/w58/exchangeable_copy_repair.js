'use strict';

function check(ok, why) {
  if (!ok) throw Error(why);
}

function weight(mask) {
  let w=0;
  for (;mask;mask&=mask-1) w++;
  return w;
}

function squares(n) {
  const q=[];
  const edge=(x,i)=>i*(1<<(n-1))+(x&((1<<i)-1))+((x>>(i+1))<<i);
  for(let x=0;x<(1<<n);x++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    if (x&((1<<i)|(1<<j))) continue;
    q.push({x,axes:(1<<i)|(1<<j),edges:[edge(x,i),edge(x^(1<<j),i),edge(x,j),edge(x^(1<<i),j)]});
  }
  return q;
}

function geometricControls() {
  const faces=squares(3);
  let allowed=0, empty=0, positive=0;
  for(let mask=0;mask<4096;mask++){
    const totals=faces.map(f=>f.edges.reduce((s,e)=>s+((mask>>e)&1),0));
    if(!totals.every(s=>s===0||s===3))continue;
    allowed++;
    if(totals.includes(0)){check(mask===0,'empty face propagation');empty++;}
    else {check(2*weight(mask)===18,'odd face occupancy');positive++;}
  }
  const five=squares(5), reached=new Set([0]), queue=[0];
  for(let i=0;i<queue.length;i++)for(let j=0;j<five.length;j++){
    const a=five[queue[i]], b=five[j];
    if(weight(a.axes|b.axes|(a.x^b.x))<=3 && !reached.has(j)){
      reached.add(j);queue.push(j);
    }
  }
  check(reached.size===80,'square connectivity in Q5');
  return {threeCubeMasks:4096,allowed,empty,positive,connectedFiveCubeSquares:reached.size};
}

function latticeControls() {
  function det(a) {
    if(!a.length)return 1;
    return a[0].reduce((s,x,i)=>s+(i%2?-1:1)*x*
      det(a.slice(1).map(r=>r.filter((_,j)=>j!==i))),0);
  }
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const vec=c=>[0,1,2,3].map(i=>(c>>i)&1);
  const rows=[7,11,13,14].map(vec), controls=[];
  check(Math.abs(det(rows))===3,'index three');
  for(let x=1;x<15;x++)if([1,2].includes(weight(x))){
    const five=[...rows,vec(x)], minors=five.map((_,i)=>det(five.filter((_,j)=>i!==j)));
    const index=minors.reduce(gcd,0);
    check(index===1,'full rank lattice');
    controls.push({extraPattern:x,index});
  }
  return controls;
}

function exactLaw(k, extra) {
  const columns=[[0,4],...[7,11,13,14].map(x=>[x,10]),...extra.map(x=>[x,1])];
  const den=columns.reduce((s,[,w])=>s+w,0), q=columns.reduce((s,[x,w])=>s+(x&1)*w,0);
  for(let j=0;j<4;j++)check(columns.reduce((s,[x,w])=>s+((x>>j)&1)*w,0)===q,'axis bias');
  const stride=k+1, encode=t=>t.reduceRight((s,x)=>s*stride+x,0);
  const jumps=columns.map(([x,w])=>[encode([0,1,2,3].map(i=>(x>>i)&1)),BigInt(w)]);
  let mass=new Map([[0,1n]]);
  for(let i=0;i<k;i++){
    const n=new Map();
    for(const [v,c] of mass)for(const [d,w] of jumps)n.set(v+d,(n.get(v+d)||0n)+c*w);
    mass=n;
  }
  let sum=0n;
  const margins=Array.from({length:4},()=>Array(k+1).fill(0n));
  for(const [v,c] of mass){
    sum+=c;let a=v;
    for(let i=0;i<4;i++){margins[i][a%stride]+=c;a=Math.floor(a/stride);}
  }
  check(sum===BigInt(den)**BigInt(k),'convolution total');
  let choose=1n;
  for(let r=0;r<=k;r++){
    const expected=choose*BigInt(q)**BigInt(r)*BigInt(den-q)**BigInt(k-r);
    check(margins.every(a=>a[r]===expected),'exact binomial marginal');
    choose=choose*BigInt(k-r)/BigInt(r+1);
  }
  const window=Array.from({length:k+1},(_,r)=>r).filter(r=>4*(den*r-k*q)**2<=k*den**2);
  let zeros=0, smallest=null, positive=0;
  for(const a of window)for(const b of window)for(const c of window)for(const d of window){
    const m=mass.get(encode([a,b,c,d]))||0n;
    if(!m){zeros++;continue;}positive++;
    if(smallest===null||m<smallest)smallest=m;
  }
  check(positive+zeros===window.length**4 && positive>0,'central window count');
  return {copies:k,extraPatterns:extra,bias:[q,den],centralCounts:window,
    positiveCentralTuples:positive,absentCentralTuples:zeros,smallestPositiveNumerator:String(smallest),denominator:String(sum)};
}


function boundedCorrelationControls() {
  const types=[[1,2,4,8],[3,12],[5,6,9,10]];
  const tested=[];
  for(const orbit of types){
    const support=new Set([0,7,11,13,14,...orbit]);
    const pairCounts=[];
    for(let i=0;i<4;i++){
      let pairs=0;
      for(const x of support)if(!(x&(1<<i)) && support.has(x|(1<<i)))pairs++;
      check(pairs>0,'each side can vary while the other three are fixed');
      pairCounts.push(pairs);
    }
    tested.push({orbit,sideCompletionCounts:pairCounts});
  }
  return tested;
}

function orbitControls(k,perm) {
  const words=1<<k, unvisited=new Set(Array.from({length:words},(_,i)=>i)), orbits=[];
  function permute(x) {
    let v=0;for(let i=0;i<k;i++)if((x>>i)&1)v|=1<<perm[i];
    return v;
  }
  while(unvisited.size){
    const orbit=[];let a=unvisited.values().next().value;
    while(unvisited.has(a)){unvisited.delete(a);orbit.push(a);a=permute(a);}
    orbits.push(orbit);
  }
  const copyOrbit=Math.min(...orbits.filter(v=>weight(v[0])===1).map(v=>v.length));
  let tests=0, coefficientChecks=0;
  for(let mask=0;mask<(1<<orbits.length);mask++){
    const values=Array(words).fill(0);
    orbits.forEach((items,i)=>{if((mask>>i)&1)items.forEach(x=>{values[x]=1;});});
    const mass=values.reduce((a,b)=>a+b,0), varianceNumerator=mass*(words-mass);
    const walsh=Array.from({length:words},(_,s)=>values.reduce((a,b,x)=>
      a+(weight(s&x)%2 ? -b : b),0));
    for(const orbit of orbits)if(orbit[0]){
      const d=weight(orbit[0]);
      check(d*orbit.length>=copyOrbit,'set-orbit lower bound');
      for(const u of orbit){
        check(walsh[u]===walsh[orbit[0]],'invariant coefficient');
        check(walsh[u]**2*copyOrbit<=d*varianceNumerator,'Fourier orbit bound');
        coefficientChecks++;
      }
    }
    tests++;
  }
  return {copies:k,permutation:perm,smallestCopyOrbit:copyOrbit,invariantRules:tests,coefficientChecks};
}


function commonHeadControls() {
  // On three copies, represent each side's row by its eight truth-table bits.
  const k = 3, words = 1 << k, rules = 1 << words;
  const laws = [[1,2,4,8],[3,12],[5,6,9,10]];
  return laws.map(extra => {
    const columns = [[0,1], ...[7,11,13,14].map(z => [z,4]),
      ...extra.map(z => [z,1])];
    const denominator = columns.reduce((a,c) => a+c[1],0);
    const num = columns.reduce((a,c) => a+(c[0]&1)*c[1],0);
    const total = denominator ** k;
    const marginal = Array.from({length:words},(_,x) =>
      num ** weight(x) * (denominator-num) ** (k-weight(x)));
    const tests = [];
    for (let a=0; a<columns.length; a++) for (let b=0; b<columns.length; b++) {
      for (let c=0; c<columns.length; c++) {
        const cc=[columns[a],columns[b],columns[c]];
        const sides=Array.from({length:4},(_,t) => cc.reduce(
          (s,col,i) => s+(((col[0]>>t)&1)<<i),0));
        tests.push({sides, mass:cc[0][1]*cc[1][1]*cc[2][1]});
      }
    }
    const high=[];
    for (let f=0; f<rules; f++) {
      const bit=x => (f>>x)&1;
      const mu=marginal.reduce((a,c,x) => a+c*bit(x),0);
      if (2*mu<=total) continue;
      let active=0;
      for (let t=0;t<k;t++) {
        if (marginal.some((_,x) => bit(x)!==bit(x^(1<<t)))) active|=1<<t;
      }
      const parallel=tests.map(({sides}) => bit(sides[0])*bit(sides[1]));
      const across=tests.map(({sides}) => bit(sides[2])*bit(sides[3]));
      const hit=parallel.reduce((v,k,t) => v+k*tests[t].mass,0);
      check(hit>=2*mu-total,'parallel marginal lower bound');
      high.push({mu,active,parallel,across,hit});
    }
    let pairs=0,disjoint=0,zeroHit=0;
    for (const a of high) for (const b of high) {
      const hit=tests.reduce((v,e,t) => v+e.mass*a.parallel[t]*b.across[t],0);
      pairs++;
      if (!hit) {check((a.active&b.active)!==0,'shared real dependence');zeroHit++;}
      if (!(a.active&b.active)) {
        check(hit*total===a.hit*b.hit,'private disjoint coordinates independent');
        check(hit*total>=(2*a.mu-total)*(2*b.mu-total),'positive four-edge budget');
        disjoint++;
      }
    }
    return {extra,threshold:'strictly over half',highRules:high.length,pairs,disjoint,zeroHit};
  });
}

const laws=[8,12,16,24].flatMap(k=>[[1,2,4,8],[3,12],[5,6,9,10]].map(s=>exactLaw(k,s)));
check(laws.filter(l=>l.copies===24).every(l=>l.absentCentralTuples===0),'tested twenty-four-copy central windows');
console.log(JSON.stringify({format:'exchangeable-copy-repair-v1',geometricControls:geometricControls(),
  latticeControls:latticeControls(),exactConvolutions:laws,
  sideCorrelationControls:boundedCorrelationControls(),
  commonHeadControls:commonHeadControls(),
  permutationControls:[[3,[1,2,0]],[4,[1,2,3,0]],[4,[1,0,3,2]],[4,[0,2,3,1]]].map(([k,p])=>orbitControls(k,p))},null,2));
