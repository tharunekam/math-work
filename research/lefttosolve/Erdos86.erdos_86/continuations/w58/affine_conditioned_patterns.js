"use strict";

// Integral checks on affine fibers, cube isometries and independent cell assignments.
function check(ok, label) { if (!ok) throw Error(label); }
function weight(x) { let n=0; while (x) {x &= x-1; n++;} return n; }
function bit(x,i) { return (x>>>i)&1; }
function binom(n,r) {
  if (r<0 || r>n) return 0;
  let v=1;
  for(let i=1;i<=r;i++) v=v*(n-i+1)/i;
  return v;
}
function eachSystem(n, callback) {
  const size=1<<n;
  callback([]);
  for(let a=1;a<size;a++) callback([a]);
  for(let a=1;a<size;a++) for(let b=a+1;b<size;b++)
    if(b<(a^b)) callback([a,b]);
}
function fibers(n,system) {
  const parts=Array.from({length:1<<system.length},()=>[]);
  for(let x=0;x<(1<<n);++x) {
    let u=0;
    for(let i=0;i<system.length;++i) u|=(weight(x&system[i])%2)<<i;
    parts[u].push(x);
  }
  return parts;
}

function checkSeven() {
  const n=7,b=3,total=1<<n;
  const cell=x=>(weight(x&7)>=2?1:0)+(weight((x>>3)&7)>=2?2:0);
  const cellSizes=[0,0,0,0];
  for(let x=0;x<total;x++) cellSizes[cell(x)]++;
  check(cellSizes.every(v=>v===32),"cells including unused coordinate");
  let flats=0,weights=0,modular=0,taggedFibers=0;
  eachSystem(n,system=>{
    const parts=fibers(n,system),d=system.length;
    const aggregate=Array(n).fill(0);
    for(const A of parts) {
      flats++;
      check(A.length*(1<<d)===total,"affine fiber size");
      const cc=[0,0,0,0];
      for(const x of A) cc[cell(x)]++;
      check(cc.every(v=>v*4<=A.length*(1<<d)),"cell range on flat");
      for(let block=0;block<2;block++) {
        const wc=Array(b+1).fill(0),res=[0,0,0];
        for(const x of A) {const w=weight((x>>>(3*block))&7);wc[w]++;res[w%3]++;}
        const free=b-d;
        for(const w of wc) {
          check(w*(1<<free)<=A.length*(d+1)*binom(free,Math.floor(free/2)),
            "pivot bound on a single weight");
          weights++;
        }
        const norm=(2*res[0]-res[1]-res[2])**2+3*(res[1]-res[2])**2;
        check(norm*4**b<=4*A.length**2*4**d*3**b,"third-root characteristic bound");
        modular++;
      }
      for(let i=0;i<n;i++) {
        let crossings=0;
        for(const x of A) if(cell(x)!==cell(x^(1<<i))) crossings++;
        aggregate[i]+=crossings;
        if(i===6) check(crossings===0,"unused coordinate never crosses");
        taggedFibers++;
      }
    }
    check(aggregate.every((v,i)=>v===(i===6?0:total/2)),"exact average over all cosets");
  });
  // One bit decides its entire odd block on a flat given by complementary pairs.
  for(let k=1;k<=4;k++) {
    const width=2*k+1;
    let onFlat=0;
    for(let x=0;x<(1<<width);x++) {
      if(!Array.from({length:k},(_,j)=>bit(x,2*j)!==bit(x,2*j+1)).every(Boolean)) continue;
      onFlat++;
      check((weight(x)>k)===!!bit(x,width-1),"majority affine obstruction");
    }
    check(onFlat===1<<(width-k),"sharp example codimension");
  }
  return {flats,weights,modular,taggedFibers,cellSizes};
}

function checkThree() {
  const n=3,source=0x15f,isometries=[],tuples=[];
  const cell=x=>weight(x)>=2?1:0;
  function present(mask,x,i) {
    const lower=(x&((1<<i)-1))|((x>>>(i+1))<<i);
    return bit(mask,4*i+lower);
  }
  for(let a=0;a<3;a++) for(let b=0;b<3;b++) if(a!==b) {
    tuples.push([a,b]);
    const perm=[a,b,3-a-b];
    for(let shift=0;shift<8;shift++) {
      const vert=Array.from({length:8},(_,x)=>shift^(bit(x,0)<<perm[0])^
                                (bit(x,1)<<perm[1])^(bit(x,2)<<perm[2]));
      isometries.push({perm,vert});
    }
  }
  function pattern(h,x,i,j) {
    return h(x,i)+2*h(x,j)+4*h(x^(1<<j),i)+8*h(x^(1<<i),j);
  }
  const event=[p=>(p&5)===5,p=>p===0,p=>(p&1)!==0,p=>weight(p)===3];
  const trueRow=(x,i)=>present(source,x,i);
  const target=Array(16).fill(0);
  for(const [i,j] of tuples) for(let x=0;x<8;x++) target[pattern(trueRow,x,i,j)]++;
  check(target[15]===0,"source square free");
  const eventMass=event.map(f=>target.reduce((s,k,p)=>s+(f(p)?k:0),0));
  const flags=isometries.map(({perm,vert})=>
    tuples.map(([i,j])=>Array.from({length:8},(_,x)=>pattern(
      (root,axis)=>trueRow(vert[root],perm[axis]),x,i,j))));
  let isometryLaws=0,cellMeans=0,variances=0,glued=0,corners=0;
  for(let t=0;t<tuples.length;t++) for(let x=0;x<8;x++) {
    const got=Array(16).fill(0);
    for(const samples of flags) got[samples[t][x]]++;
    check(got.every((v,p)=>v===target[p]),"ideal labelled law at fixed root");
    isometryLaws++;
  }
  eachSystem(n,system=>{
    for (const A of fibers(n,system)) for(let t=0;t<tuples.length;t++) {
      for(let e=0;e<event.length;e++) {
        const C=[A.filter(x=>!cell(x)),A.filter(x=>cell(x))];
        const vals=C.map(roots=>flags.map(s=>roots.reduce((c,x)=>c+(event[e](s[t][x])?1:0),0)));
        const means=vals.map(v=>v.reduce((s,x)=>s+x,0));
        check(means.every((m,i)=>m===C[i].length*eventMass[e]),"ideal means on arbitrary intersections");
        cellMeans+=2;
        const vari=vals.map((v,i)=>48*v.reduce((s,x)=>s+x*x,0)-means[i]**2);
        let independentSquareSum=0;
        for(const v of vals[0]) for(const w of vals[1]) independentSquareSum+=(v+w)**2;
        check(independentSquareSum*48**2-(48*(means[0]+means[1]))**2===
          (vari[0]+vari[1])*48**2,"variance under independent isometries");
        check(4*(vari[0]+vari[1])<=48**2*(C[0].length**2+C[1].length**2),
          "bounded cell variables");
        variances++;
      }
    }
  });
  for(let u=0;u<48;u++) for(let v=0;v<48;v++) {
    const picks=[u,v];
    function retained(x,i) {
      if(cell(x)!==cell(x^(1<<i))) return 0;
      const iso=isometries[picks[cell(x)]];
      return trueRow(iso.vert[x],iso.perm[i]);
    }
    for(let t=0;t<tuples.length;t++) for(let x=0;x<8;x++) {
      const [i,j]=tuples[t],after=pattern(retained,x,i,j);
      check(after!==15,"actual glued graph is square free");
      const interior=[x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)].every(y=>cell(y)===cell(x));
      if(interior) check(after===flags[picks[cell(x)]][t][x],"ideal agrees on the full interior face");
      corners++;
    }
    glued++;
  }
  return {sourceHex:source.toString(16),isometries:isometries.length,isometryLaws,
    cellMeans,variances,independentGluings:glued,actualTaggedFaces:corners};
}
function checkPenalized() {
  const size=4,n=3,even=[0,3,5,6];
  function edgeAt(mask,x,i) {
    return bit(mask,4*i+((x&((1<<i)-1))|((x>>>(i+1))<<i)));
  }
  const cubeFaces=[];
  for(let i=0;i<n;i++) for(let j=0;j<i;j++) for(let x=0;x<8;x++)
    if((x&((1<<i)|(1<<j)))===0) {
      let s=0;
      for(let e=0;e<12;e++) {
        const f=1<<e;
        if(edgeAt(f,x,i)||edgeAt(f,x,j)||edgeAt(f,x^(1<<i),j)||edgeAt(f,x^(1<<j),i)) s|=f;
      }
      cubeFaces.push(s);
    }
  const weights=Array.from({length:4096},(_,i)=>weight(i));
  const graphs=weights.map((_,i)=>i).filter(g=>cubeFaces.every(f=>(f&g)!==f));
  const max=Math.max(...graphs.map(g=>weights[g]));
  const spaces=[ [even], [[0,3],[5,6]], [[0,5],[3,6]], [[0,6],[3,5]], even.map(x=>[x]) ];
  const residual=[];
  for(const a of graphs) residual[a]=spaces.map(parts=>{
    let sum=0;
    for(const A of parts) for(let i=0;i<n;i++) for(let j=0;j<n;j++) if(i!==j) {
      let u=0,v=0;
      for(const x of A) {
        u+=edgeAt(a,x,i)*edgeAt(a,x^(1<<j),i);
        v+=edgeAt(a,x,j)*edgeAt(a,x^(1<<i),j);
      }
      sum+=parts.length*u*v;
    }
    return sum; // denominator n(n−1)*size²
  });
  let optima=0,comparisons=0,lip=0;
  for(const a of graphs) for(const [num,den] of [[1,3],[1,4],[1,10]]) {
    let best=-1,f=a;
    for(const j of graphs) {
      const s=den*weights[j]-num*weights[j^a];
      if(s>best){best=s;f=j;}
    }
    check(weights[f]>=weights[a],"penalty comparison to initial graph");
    check(num*weights[f^a]<=den*(max-weights[a]),"total edited-edge bound");
    for(const j of graphs) {
      const gain=weights[j]-weights[f],cost=weights[j^f],deleted=weights[f&~j];
      check(den*gain<=num*cost,"global gain per edit");
      if(2*num*deleted<den-num) check(gain<=0,"small improving exchanges excluded");
      comparisons++;
    }
    for(let k=0;k<spaces.length;k++) {
      check(12*Math.abs(residual[a][k]-residual[f][k])<=
        4*n*(n-1)*size**2*weights[a^f],"edit bound on all three-cube even-shore sketches");
      lip++;
    }
    optima++;
  }
  return {graphs:graphs.length,penalizedMaximizers:optima,competitors:comparisons,residualBounds:lip};
}

function checkAffineConcentration() {
  let checkedFlats=0, characters=0, atoms=0, extremalExamples=0;
  for(let n=1;n<=7;n++) eachSystem(n,system=>{
    const s=n-2*system.length;
    if(s<=0) return;
    const even=s-s%2, numerator=2*binom(even,even/2);
    for(const flat of fibers(n,system)) {
      const counts=Array(n+1).fill(0),third=[0,0,0],fourth=[0,0,0,0];
      for(const x of flat) {
        const w=weight(x);
        counts[w]++; third[w%3]++; fourth[w%4]++;
      }
      const norm4=(fourth[0]-fourth[2])**2+(fourth[1]-fourth[3])**2;
      const norm3=(2*third[0]-third[1]-third[2])**2+3*(third[1]-third[2])**2;
      check(norm4*2**s<=flat.length**2,"systematic fourth-root bound");
      check(norm3*4**s<=4*flat.length**2*3**s,"systematic third-root bound");
      characters+=2;
      for(const count of counts) {
        check(count*2**even<=numerator*flat.length,"weight atom bound");
        atoms++;
      }
      checkedFlats++;
    }
  });
  for(let n=1;n<=12;n++) for(let d=0;2*d<=n;d++) {
    const s=n-2*d,counts=Array(n+1).fill(0);
    for(let x=0;x<2**n;x++) {
      let complementary=true;
      for(let j=0;j<d;j++) if(bit(x,2*j)===bit(x,2*j+1)) complementary=false;
      if(complementary) counts[weight(x)]++;
    }
    for(let w=0;w<=n;w++) check(counts[w]===2**d*binom(s,w-d),"complementary-pair exact mass");
    extremalExamples++;
  }
  return {checkedFlats,characters,atoms,extremalExamples};
}
function checkModularCells() {
  const q=7;
  let polynomials=0,lifts=0,weightedCharacters=0,taggedEvents=0;
  for(let code=1;code<q**5;code++) {
    let value=code;
    const coef=Array.from({length:5},()=>{
      const digit=value%q; value=Math.floor(value/q); return digit;
    });
    let roots=0;
    for(let u=0;u<q;u++) {
      let polynomial=0, lift=0;
      for(let h=4;h>=0;h--) {
        polynomial=polynomial*u+coef[h];
        lift=lift*u+q*coef[h]+q*q*(h+1);
      }
      if(polynomial%q===0) roots++;
      else check(lift%(q*q)!==0,"nonroot survives a common power lift");
      lifts++;
    }
    check(roots<=4,"Vandermonde nonzero-frequency distance");
    polynomials++;
  }
  // Exact squared third-root norms, with two overlapping cyclic sums.
  for(let n=1;n<=7;n++) eachSystem(n,system=>{
    const d=system.length;
    for(const flat of fibers(n,system)) {
      for(let first=0;first<3;first++) for(let second=0;second<3;second++) {
        if(first===0 && second===0) continue;
        const coeff=Array.from({length:n},(_,i)=>(first+second*(i%3))%3);
        const nonzero=coeff.filter(v=>v!==0).length;
        const power=Math.max(0,nonzero-2*d),counts=[0,0,0];
        for(const x of flat) {
          let phase=0;
          for(let i=0;i<n;i++) phase+=bit(x,i)*coeff[i];
          counts[phase%3]++;
        }
        const norm=(2*counts[0]-counts[1]-counts[2])**2+3*(counts[1]-counts[2])**2;
        check(norm*4**power<=4*flat.length**2*3**power,"weighted systematic Fourier bound");
        weightedCharacters++;
      }
    }
  });
  const n=6,M=25,w=8;
  function residues(x) {
    const y=[0,0];
    for(let i=0;i<n;i++) if(bit(x,i)) {y[0]++;y[1]+=i%3;}
    return y.map(v=>v%M);
  }
  function nearBoundary(v,r) {
    for(let j=0;j<M;j+=w) {
      const dist=Math.abs(j-v);
      if(Math.min(dist,M-dist)<=r) return true;
    }
    return false;
  }
  for(let t=0;t<M;t++) for(let s=0;s<M;s++) for(let x=0;x<2**n;x++) {
    const shifts=[s,t];
    const pos=z=>residues(z).map((v,i)=>(v+shifts[i])%M);
    const y=pos(x);
    for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) {
      const vertices=[x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)];
      for(let h=0;h<2;h++) {
        const crossed=vertices.some(z=>Math.floor(pos(z)[h]/w)!==Math.floor(y[h]/w));
        const step=h===0?2:i%3+j%3;
        check(!crossed||nearBoundary(y[h],step),"cyclic-bin crossing charges boundary");
        taggedEvents++;
      }
    }
  }
  return {polynomials,lifts,weightedCharacters,taggedEvents};
}
console.log(JSON.stringify({q3:checkThree(),q7:checkSeven(),variational:checkPenalized(),affineConcentration:checkAffineConcentration(),modularCells:checkModularCells(),kernelVerified:false},null,2));
