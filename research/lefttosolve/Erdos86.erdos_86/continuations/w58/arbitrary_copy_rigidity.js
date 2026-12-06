'use strict';

function check(value, message) {
  if (!value) throw Error(message);
}

function popcount(x) {
  let n = 0;
  for (; x; x &= x - 1) n++;
  return n;
}

function truth(rule, word) {
  return (rule >> word) & 1;
}

// In the following integer numerators each cube coordinate has bias t/d.
function spectrum(row, k, t, d) {
  const n = 1 << k, v = BigInt(t * (d-t));
  const mass = Array.from({length:n}, (_,x) =>
    BigInt(t ** popcount(x) * (d-t) ** (k-popcount(x))));
  const squares = Array(n);
  for (let s=0; s<n; s++) {
    let sum = 0n;
    for (let x=0; x<n; x++) {
      let prod = 1n;
      for (let a=0; a<k; a++) if (s & (1<<a)) {
        prod *= BigInt(((x>>a)&1)*d-t);
      }
      sum += mass[x]*BigInt(row[x])*prod;
    }
    squares[s] = sum*sum * v ** BigInt(k-popcount(s));
  }
  // Divide each entry by den for its squared Fourier coefficient.
  return {squares, den:BigInt(d)**BigInt(2*k)*v**BigInt(k)};
}

function energyChecks(k,t,d) {
  const n=1<<k, count=1<<n;
  const scale=BigInt(1<<k);
  const row=Array(n), bit=(a,j) => ((a&((1<<j)-1))|((a>>j)<<(j+1)));
  let identities=0;
  for (let f=0; f<count; f++) {
    for(let x=0;x<n;x++) row[x]=truth(f,x);
    const full=spectrum(row,k,t,d);
    const weighted=full.squares.map((v,s) => v*(scale>>BigInt(popcount(s))));
    const initial=weighted.reduce((a,b) => a+b,0n);
    for(let j=0;j<k;j++) {
      const corrected=weighted.reduce((s,v,a) => s+((a&(1<<j))?v:0n),initial);
      let sum=0n, den=0n;
      for(let b=0;b<2;b++) {
        const fiber=Array.from({length:n/2},(_,x)=>row[bit(x,j)|(b<<j)]);
        const child=spectrum(fiber,k-1,t,d);
        const numerator=child.squares.reduce((s,v,a) =>
          s+v*((scale/2n)>>BigInt(popcount(a))),0n);
        sum+=BigInt(b?t:d-t)*numerator;
        den=BigInt(d)*child.den*(scale/2n);
      }
      check(corrected*den===sum*full.den*scale,'restricted noise energy increment');
      identities++;
    }
  }
  return {copies:k,bias:[t,d],rowTables:count,identities};
}

function triangleColumns(k,t,d) {
  let columns=[{x:0,y:0,z:0,mass:1}];
  const states=[[0,0,0,2*d-3*t],[0,1,1,t],[1,0,1,t],[1,1,0,t]];
  for(let i=0;i<k;i++) {
    const next=[];
    for(const c of columns) for(const [x,y,z,m] of states) if(m) {
      next.push({x:c.x|(x<<i),y:c.y|(y<<i),z:c.z|(z<<i),mass:c.mass*m});
    }
    columns=next;
  }
  return columns;
}

function mixedTests(k,t,d) {
  const n=1<<k, count=1<<n, total=(2*d)**k;
  const columns=triangleColumns(k,t,d);
  check(columns.reduce((a,c)=>a+c.mass,0)===total,'triangle column mass');
  const testPairs=Array.from({length:count},()=>Array(count));
  for (let i=0;i<count;i++) for(let j=0;j<count;j++) {
    let parallel=0,adjacent=0;
    for(const c of columns) {
      const {x,y,z,mass}=c;
      parallel+=mass*truth(i,x)*truth(j,y)*truth(j,z);
      adjacent+=mass*truth(i,x)*truth(j,x)*truth(i,y)*truth(j,z);
    }
    testPairs[i][j]=[parallel,adjacent];
  }
  const weights=[1,2,3], w=6;
  let mixed=0, strictParallel=0, strictAdjacent=0, spectra=0;
  const length = k===2 ? count**3 : 320;
  for (let s=0;s<length;s++) {
    const rules= k===2 ? [s%count,Math.floor(s/count)%count,Math.floor(s/count**2)] :
      [s%count,(53*s+19)%count,(141*s+13)%count];
    const row=Array.from({length:n},(_,x)=>rules.reduce(
      (a,r,i)=>a+weights[i]*truth(r,x),0));
    const g=(x,y)=>rules.reduce((a,r,i)=>a+weights[i]*truth(r,x)*truth(r,y),0);
    let par=0,adj=0,ff=0,gg=0,first=0,frac=0;
    for(const {x,y,z,mass} of columns) {
      par+=mass*row[x]*g(y,z);
      adj+=mass*g(x,y)*g(x,z);
      ff+=mass*row[x]*row[y];
      gg+=mass*g(x,y);
      first+=mass*row[x];
      frac+=mass*row[x]*(w-row[x]);
    }
    for(let h=0;h<2;h++) {
      let direct=0;
      for(let i=0;i<3;i++) for(let j=0;j<3;j++)
        direct+=weights[i]*weights[j]*testPairs[rules[i]][rules[j]][h];
      check(direct===(h?adj:par),'both physical positions after averaging');
    }
    const parBound=2*ff-w*first;
    const adjBound=Math.max(0,2*gg-first);
    check(par>=parBound,'parallel duplicated positions');
    check(adj*total>=adjBound**2,'adjacent duplicated positions');
    if (par>parBound) strictParallel++;
    if (adj*total>adjBound**2) strictAdjacent++;
    if ((s%13)===0) {
      const {squares,den}=spectrum(row,k,t,d);
      const a=BigInt(d-2*t), b=BigInt(2*(d-t)), wt=BigInt(w), T=BigInt(total);
      const op=squares.reduce((u,v,m) => u+v*a**BigInt(popcount(m))*
        b**BigInt(k-popcount(m)),0n);
      check(op*T===BigInt(ff)*den*b**BigInt(k),'mixed triangle noise spectrum');
      // All terms below have common denominator w² T² den b³ d.
      const mult=den*b**3n*BigInt(d);
      const lhs=BigInt(2*ff-w*first)*T*mult;
      const meanTerm=2n*(b-a)*BigInt(first)*(BigInt(d*first)-BigInt(t)*wt*T)*den*b**2n;
      const tail=squares.reduce((u,v,m)=>u+(popcount(m)>=2?v:0n),0n);
      const tailTerm=2n*(a**3n-a*b**2n)*tail*T*T*BigInt(d);
      const fractionalTerm=2n*(-a)*BigInt(frac)*T*den*b**2n*BigInt(d);
      check(lhs>=meanTerm+tailTerm+fractionalTerm,'positive fractional stability term');
      spectra++;
    }
    mixed++;
  }
  return {copies:k,bias:[t,d],orderedRulePairs:count**2,mixedSystems:mixed,
    strictParallel,strictAdjacent,mixedSpectralIdentities:spectra};
}


function contextChecks(n) {
  // Distinct projections serve as local rule labels. Enumerate every two-label
  // partition of the even shore, including the sharp single-parity cuts.
  const vertices=Array.from({length:1<<n},(_,v)=>v).filter(v=>popcount(v)%2===0);
  const index=new Map(vertices.map((v,i)=>[v,i]));
  let partitions=0, transitions=0, maximal=0;
  for(let lab=0;lab<2**vertices.length;lab++) {
    let changed=0;
    for(let x=0;x<vertices.length;x++) for(let i=0;i<n;i++) for(let j=0;j<n;j++) {
      const y=index.get(vertices[x]^(1<<i)^(1<<j));
      changed+=((lab>>x)^(lab>>y))&1;
      transitions++;
    }
    // Independent input bits of bias 3/5 disagree on 12 out of 25 choices.
    const pDen=5, expected=12*changed;
    const disagreement=Array.from({length:4},(_,s)=>{
      const w=(s&1?3:2)*(s&2?3:2);
      return w*((s&1)^((s>>1)&1))*changed;
    }).reduce((a,b)=>a+b,0);
    check(disagreement===expected && expected===2*3*(pDen-3)*changed,
      'exact spatial selector transport');
    maximal=Math.max(maximal,changed);
    partitions++;
  }
  return {dimension:n,partitions,transitions,maximalDifferentLabels:maximal};
}


function targetedContextChecks(n) {
  const vertices=Array.from({length:1<<n},(_,v)=>v);
  const even=vertices.filter(v=>!(popcount(v)%2));
  const odd=vertices.filter(v=>popcount(v)%2);
  const eid=new Map(even.map((v,i)=>[v,i]));
  const oid=new Map(odd.map((v,i)=>[v,i]));
  const scale=n===3?6:12; // divisible by every positive cell size
  const linear=new Set();
  for(let s=0;s<(1<<n);s++) {
    let table=0;
    for(let i=0;i<even.length;i++) table|=(popcount(s&even[i])%2)<<i;
    linear.add(table); linear.add(table^((1<<even.length)-1));
  }
  let biasedRemote=0,largestNumerator=0,targetedPairs=0,flatCases=0;
  for(let c=0;c<2**even.length;c++) {
    const color=v=>(c>>eid.get(v))&1;
    const near=Array(odd.length*n).fill(0), far=near.slice();
    for(const z of odd) {
      const cells=[[],[]];
      for(let i=0;i<n;i++) cells[color(z^(1<<i))].push(i);
      for(const axes of cells) for(const i of axes) for(const j of axes) {
        const w=scale/axes.length;
        check(color(z^(1<<i))===color(z^(1<<j)),'same even context');
        near[oid.get(z)*n+i]+=w;
        far[oid.get(z^(1<<i)^(1<<j))*n+i]+=w;
        targetedPairs++;
      }
    }
    check(near.every(v=>v===scale),'original incident edge marginals');
    check(far.reduce((a,b)=>a+b,0)===near.length*scale,'remote marginal total');
    if(far.some(v=>v!==scale)) biasedRemote++;
    if(linear.has(c)) {
      check(far.every(v=>v===scale),'exact linear-sketch remote marginal');
      flatCases++;
    }
    largestNumerator=Math.max(largestNumerator,...far);
  }
  return {dimension:n,colorings:2**even.length,flatCases,targetedPairs,
    biasedRemote,maxRemoteMarginalRatio:[largestNumerator,scale]};
}

console.log(JSON.stringify({format:'arbitrary-copy-rigidity-v1',
  targetedContexts:[3,4].map(targetedContextChecks),
  spatialSelectors:[3,4,5].map(contextChecks),
  energy:[[2,3,5],[3,3,5],[3,2,3]].map(xs=>energyChecks(...xs)),
  duplication:[[2,3,5],[2,2,3],[3,3,5],[3,2,3]].map(xs=>mixedTests(...xs))
},null,2));
