'use strict';

// node marked_vacancy_descent.js
const receipt = {
  ternarySymmetricTables: 0, cubeGraphs: {}, retainedFaceCaps: 0,
  pairedDirectionCaps: 0, tiltedPairExpansions: 0, clippingChecks: 0,
  sufficientDecrements: 0, centeredSignTests: 0, exactTraceSplittings: 0,
  uniformNeighborDegreeBudgets: 0, markedWalshFibers: 0, exactCenteredCuts: 0, positiveWithinFaceVariances: 0,
  actualSparseFamilies: []
};
function check(ok, what) { if (!ok) throw new Error(what); }
function sum(xs) { return xs.reduce((x,y) => x+y, 0n); }
function table(data, unit, cutoff, withTrace) {
  const m = data.length, mB = BigInt(m), d = mB*BigInt(m-1)*unit;
  const rows = data.map(r => sum(r)), s = sum(rows), z = rows.map(x => mB*x-s);
  const a = sum(z.map(x => x*x)), ab = sum(z.map(x => x<0n ? -x : x));
  const b = data.map((r,i) => r.map((x,j) => i===j ? s : x*mB*BigInt(m-1)));
  const u = cutoff*d-s;
  const rawWeights = rows.map(x => cutoff*d-mB*x);
  check(sum(rawWeights) === mB*u, 'normalization');
  check(sum(z) === 0n, 'center');
  let tilted=0n, quadratic=0n;
  for (let i=0;i<m;i++) {
    check(sum(b[i]) === mB*s+BigInt(m-1)*z[i], 'diagonal convention');
    for (let j=0;j<m;j++) {
      tilted += rawWeights[i]*rawWeights[j]*b[i][j];
      quadratic += z[i]*z[j]*b[i][j];
    }
  }
  check(tilted === s*mB*mB*u*u-2n*u*BigInt(m-1)*a+quadratic, 'quadratic expansion');
  check(2n*quadratic <= d*ab*ab && ab*ab <= mB*a, 'positive part bound');
  receipt.tiltedPairExpansions++;
  if (a > 0n) receipt.positiveWithinFaceVariances++;
  if (u > 0n && 2n*BigInt(m-2)*u >= mB*d) {
    check(tilted <= s*mB*mB*u*u-mB*u*a, 'sufficient decrement');
    receipt.sufficientDecrements++;
  }
  const sampleMarks = Array.from({length:m}, (_,i) => BigInt((5*i+3)%7-3));
  const total = sum(sampleMarks), marks = sampleMarks.map(x => mB*x-total);
  const bound = marks.reduce((v,x) => v>(x<0n?-x:x) ? v:(x<0n?-x:x),1n);
  let plus=0n, minus=0n, q=0n;
  for(let i=0;i<m;i++) for(let j=0;j<m;j++){
    const v=b[i][j], x=marks[i], y=marks[j];
    plus += (bound+x)*(bound+y)*v; minus += (bound-x)*(bound-y)*v;
    q += x*y*v;
  }
  check(plus+minus === 2n*(bound*bound*mB*mB*s+q),'paired sign tests');
  receipt.centeredSignTests++;
  if(withTrace) {
    // PBP in the same normalization, scaled by m to remain integral.
    const rz=b.map(row=>sum(row)-mB*s);
    const k=b.map((r,i)=>r.map((v,j)=>mB*(v-s)-rz[i]-rz[j]));
    check(k.every(row=>sum(row)===0n),'K centered');
    let traceB=0n, traceK=0n, cross=0n;
    for(let i=0;i<m;i++)for(let j=0;j<m;j++){
      cross+=rz[i]*k[i][j]*rz[j];
      for(let h=0;h<m;h++){traceB+=b[i][j]*b[j][h]*b[h][i]; traceK+=k[i][j]*k[j][h]*k[h][i];}
    }
    // In the constant/centered decomposition of B, the matrix is
    // [[m*s,rz'/sqrt(m)], [rz/sqrt(m),K/m]].
    check(mB**3n*traceB === mB**6n*s**3n+traceK+3n*mB**3n*s*sum(rz.map(x=>x*x))+3n*mB*cross,'trace decomposition');
    receipt.exactTraceSplittings++;
  }
}
function examine(m, edge, name, trace) {
  const n=2**m, unit=BigInt(n/4), retained=Array(m).fill(0);
  const degrees=Array(n).fill(0), empty=Array.from({length:m},()=>Array(m).fill(0n));
  let nonempty=0, good=true;
  for(let x=0;x<n;x++) for(let i=0;i<m;i++) if(!(x&(1<<i)) && edge(x,i)) {
    retained[i]++;degrees[x]++;degrees[x^(1<<i)]++;
  }
  for(let i=0;i<m;i++)for(let j=0;j<i;j++) {
    for(let x=0;x<n;x++) if((x&((1<<i)|(1<<j)))===0) {
      const sides=edge(x,i)+edge(x^(1<<j),i)+edge(x,j)+edge(x^(1<<i),j);
      if(sides===4) {good=false;break;}
      if(sides===0) empty[i][j]++; else nonempty++;
    }
    if(!good)break; empty[j][i]=empty[i][j];
  }
  if(!good)return;
  const edges=retained.reduce((x,y)=>x+y,0);
  for(let i=0;i<m;i++)for(let j=0;j<i;j++){
    check(BigInt(retained[i]+retained[j]) <= 3n*(unit-empty[i][j]),'axis-pair capacity');
    receipt.pairedDirectionCaps++;
  }
  check(edges*(m-1)<=3*nonempty,'whole-face capacity');
  receipt.retainedFaceCaps++;
  for(let x=0;x<n;x++){
    let neighborSum=0;
    for(let i=0;i<m;i++) if(edge(x&~(1<<i),i))neighborSum+=degrees[x^(1<<i)];
    check(2*neighborSum<=2*m*degrees[x]-degrees[x]*(degrees[x]-1),'neighbor degrees');
    receipt.uniformNeighborDegreeBudgets++;
  }
  if(m<=3) {
    const c=m*(m-1), fullSum=Number(sum(empty.map(sum))), row=empty.map(q=>Number(sum(q)));
    for(let mask=1;mask<n;mask++){
      const J=Array.from({length:m},(_,i)=>i).filter(i=>!(mask&(1<<i)));
      const b=J.length;
      let within=0, projected=0, centered=0;
      for(let i=0;i<m;i++) {
        let actual=0, flagged=0;
        for(let x=0;x<n;x++)for(let j=0;j<m;j++) if(j!==i) {
          const base=x&~((1<<i)|(1<<j));
          const value=Number(!edge(base,i)&&!edge(base^(1<<j),i)&&!edge(base,j)&&!edge(base^(1<<i),j));
          const term=(parity(x&mask)?-1:1)*value;
          actual+=term;
          if(J.includes(i)&&J.includes(j))flagged+=term;
        }
        check(actual===flagged,'exact Walsh support readback'); receipt.markedWalshFibers++;
        if(J.includes(i))projected+=(m-1)*(m*row[i]-fullSum);
        for(let j=0;j<m;j++) {
          const tab=i===j?fullSum:c*Number(empty[i][j]);
          centered+=(m*Number(J.includes(i))-b)*(m*Number(J.includes(j))-b)*tab;
          if(i!==j&&J.includes(i)&&J.includes(j))within+=Number(empty[i][j]);
        }
      }
      check(m*m*(c*within-b*(b-1)*fullSum)===centered+2*b*projected*m,'centered cut');
      receipt.exactCenteredCuts++;
    }
  }
  table(empty,unit,1n,trace);
  // Fixed rational clipping level 1/3, applied before directional means.
  const clipped=empty.map(row=>row.map(z=>3n*z>unit?unit:3n*z));
  table(clipped,unit,2n,false); // clipped is measured in units of its cap
  receipt.clippingChecks++;
  receipt.cubeGraphs[m]=(receipt.cubeGraphs[m]||0)+1;
  if(name) receipt.actualSparseFamilies.push({dimension:m,name,edges,emptySquares:Number(sum(empty.map(sum))/2n)});
}
for(let m=2;m<=4;m++){
  const pairs=m*(m-1)/2;
  for(let bits=0;bits<3**pairs;bits++){
    let q=bits;
    const data=Array.from({length:m},()=>Array(m).fill(0n));
    for(let i=0;i<m;i++)for(let j=0;j<i;j++){data[i][j]=data[j][i]=BigInt(q%3);q=Math.floor(q/3);}
    table(data,2n,1n,true); receipt.ternarySymmetricTables++;
  }
}
for(let m=2;m<=3;m++){
  const n=2**m;
  const id=(x,i)=>i*(n/2)+(x&((1<<i)-1))+((x>>(i+1))<<i);
  for(let mask=0;mask<2**(m*n/2);mask++)examine(m,(x,i)=>(mask>>id(x,i))&1,null,true);
}
function parity(x){let p=0;while(x){p^=1;x&=x-1;}return p;}
for (const m of [8,12]) {
  for (const active of [Math.floor(m/2),m-1,m]) {
    examine(m,(x,i)=>Number(i<active && parity(x&((1<<i)-1))===0),'prefix '+active,true);
  }
  examine(m,(x,i)=>Number(i>=1 && (i>1 || !(x&1)) && parity(x&((1<<i)-1))===0),'gated prefix',true);
}
receipt.roundedMarginalTests=0; receipt.roundedPairTests=0;
for (const denominator of [2,3,4]) for(let n=2;n<=5;n++) {
  const D=BigInt(denominator), B=840n;
  for(let code=0;code<(denominator+1)**n;code++) {
    let raw=code;const input=Array.from({length:n},()=>{const x=raw%(denominator+1);raw=Math.floor(raw/(denominator+1));return x;});
    const total=input.reduce((x,y)=>x+y,0);if(total%denominator)continue;
    const count=Array.from({length:n},()=>Array(n).fill(0n));let mass=0n;
    function visit(s,depth,p) {
      const a=s.findIndex(x=>x>0&&x<denominator);
      if(a<0){
        const w=p*B**BigInt(n-depth);mass+=w;
        check(s.reduce((x,y)=>x+y,0)===total,'fixed rounded size');
        for(let i=0;i<n;i++)if(s[i])for(let j=0;j<n;j++)if(s[j])count[i][j]+=w;
        return;
      }
      const b=s.findIndex((x,i)=>i>a&&x>0&&x<denominator);check(b>=0,'integer sum');
      const up=Math.min(denominator-s[a],s[b]),dn=Math.min(s[a],denominator-s[b]);
      const unitWeight=B/BigInt(up+dn);check(unitWeight*BigInt(up+dn)===B,'exact transition');
      for(const [delta,w] of [[up,dn],[-dn,up]]){
        const t=s.slice();t[a]+=delta;t[b]-=delta;visit(t,depth+1,p*unitWeight*BigInt(w));
      }
    }
    visit(input,0,1n);check(mass===B**BigInt(n),'rounding mass');
    for(let i=0;i<n;i++){check(D*count[i][i]===BigInt(input[i])*mass,'rounded marginal');
      receipt.roundedMarginalTests++;
      for(let j=0;j<i;j++){check(D*D*count[i][j]<=BigInt(input[i]*input[j])*mass,'negative inclusion covariance');receipt.roundedPairTests++;}}
  }
}
receipt.positiveKernelCliqueControls=0;
for(let n=2;n<=4;n++)for(let code=0;code<3**n;code++){
  let v=code;const z=Array.from({length:n},()=>{const q=(v%3)-1;v=Math.floor(v/3);return q;});
  if(z.reduce((a,b)=>a+b,0)!==0)continue;
  const W=z.map(x=>z.map(y=>BigInt(2+x*y)));
  const C=[1n,BigInt(n)];
  function cl(s,k,weight){if(s.length===k)return weight;let z=0n;
    for(let i=0;i<n;i++){let f=1n;for(const a of s)f*=W[a][i];z+=cl([...s,i],k,weight*f);}return z;}
  for(let r=2;r<=6;r++){C[r]=cl([],r,1n);if(r>=3){check(C[r]*C[r-2]>=2n*C[r-1]**2n,'clique recursion');receipt.positiveKernelCliqueControls++;}}
}
console.log(JSON.stringify(receipt,null,2));
