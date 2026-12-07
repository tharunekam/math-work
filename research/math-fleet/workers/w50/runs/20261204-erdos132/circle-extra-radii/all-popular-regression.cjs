function runRegression() {
  let states = 0, groupCases = 0;
  for (let n = 1; n <= 15; n++) {
    for (let mask = 1; mask < 2 ** n; mask++) {
      const B = Array.from({length: n}, (_, i) => i).filter(i => mask & (1 << i));
      const rows = Array(n).fill(0);
      for (const a of B) for (const b of B) rows[(a-b+n)%n]++;
      const D = Array.from({length: n}, (_, i) => i).filter(g => rows[g]);
      const m = B.length, h = D.length;
      if (D.reduce((s,g) => s+rows[g], 0) !== m*m) throw Error("row mass");
      if (D.reduce((s,g) => s+m-rows[g], 0) !== m*(h-m)) throw Error("deficit mass");
      if (!D.every(g => rows[g] >= 2*m-h)) throw Error("row lower bound");
      if (2*h < 3*m) {
        for (const g of D) for (const j of D)
          if (!rows[(g+j)%n]) throw Error("small ratio set failed closure");
        groupCases++;
      }
      states++;
    }
  }
  const polynomials = new Map();
  function divide(A,B) {
    const a = A.slice(), d = B.length-1, q = Array(a.length-d).fill(0);
    for (let j=a.length-1; j>=d; j--) {
      const v=a[j]; q[j-d]=v;
      for (let i=0; i<=d; i++) a[j-d+i]-=v*B[i];
    }
    if (a.some(Boolean)) throw Error("inexact cyclotomic division");
    return q;
  }
  function phi(n) {
    if (polynomials.has(n)) return polynomials.get(n);
    let p=Array(n+1).fill(0); p[0]=-1; p[n]=1;
    for (let d=1; d<n; d++) if (n%d===0) p=divide(p,phi(d));
    polynomials.set(n,p); return p;
  }
  let rng=39013;
  function random(mod) { rng=(Math.imul(1664525,rng)+1013904223)>>>0; return Math.floor(rng/4294967296*mod); }
  const report={cyclicSubsets:states,subgroupRegime:groupCases,physicalSets:0,smallRegime:0,largeRegime:0,withCentre:0,irregularBase:0,atLeastFourOutliers:0,minimumSlack:null,oldSpokeComparisons:0,mixedSpokeComparisons:0,nonrepeatingCases:0,noncentralConfigurations:0,minimumFullBoundSlack:null,maximumLocalOverlap:0,globalBudgetCases:0,globalBudgetTightest:null,singleChargeCases:0,sharpChargeEquality:0,sharpestPopular:null};
  for (let M=5; M<=36; M++) {
    const n=2*M, ph=phi(n), dim=ph.length-1, pow=[Array(dim).fill(0)];
    pow[0][0]=1;
    for (let j=1;j<n;j++) {const prev=pow[j-1], lead=prev[dim-1];pow.push([0,...prev.slice(0,-1)].map((v,i)=>v-lead*ph[i]));}
    const sym=pow.map((p,j)=>p.map((v,i)=>v+pow[(n-j)%n][i]));
    function point(a,b,j) {return {a,b,j,key:pow[j].map((v,i)=>b*v+(i===0?a:0)).join(",")};}
    function sq(P,Q) {
      const coef=new Map();
      for (const [j,x] of [[0,P.a-Q.a],[P.j,P.b],[Q.j,-Q.b]]) coef.set(j,(coef.get(j)||0)+x);
      const terms=[...coef].filter(([,v])=>v), answer=Array(dim).fill(0);
      for (let i=0;i<terms.length;i++) {
        const [s,x]=terms[i]; answer[0]+=x*x;
        for(let j=0;j<i;j++){const [t,y]=terms[j];for(let e=0;e<dim;e++)answer[e]+=x*y*sym[(s-t+n)%n][e];}
      }
      return answer.join(",");
    }
    const center=point(0,0,0), Bfull=Array.from({length:M},(_,j)=>point(0,6,2*j)), radius=sq(Bfull[0],center);
    const groups=new Map(), baseKeys=new Set(Bfull.map(q=>q.key));
    for(const a of [-12,-6,-2,0,2,6,12]) for(const b of [0,2,3,6,9]) for(const j of [0,1,2,3,M-1,M+1]) {
      const p=point(a,b,j);if(!baseKeys.has(p.key) && sq(p,center)!==radius) groups.set(p.key,p);
    }
    const pool=[...groups.values()], centreIndex=pool.findIndex(x=>x.key===center.key);
    const radial=pool.map(x=>Bfull.map(b=>sq(x,b))), chords=Bfull.map(b=>sq(b,Bfull[0]));
    for(let trial=0;trial<220;trial++){
      const density=trial%5, B=Bfull.map((_,i)=>i).filter((_,i)=>density===0 || (density===1?i%7!==3:random(9)<=7-density));
      const m=B.length;if(m<3)continue;const k=1+random(Math.floor(m/2)), X=new Set();
      if(trial%4===0)X.add(centreIndex);while(X.size<k)X.add(random(pool.length));
      const ids=[...X], mult=new Map(), outside=new Map(), old=new Set(), rows=Array(M).fill(0);
      const add=(map,x)=>map.set(x,1+(map.get(x)||0));
      for(let i=0;i<m;i++)for(let j=0;j<m;j++){const g=(B[i]-B[j]+M)%M;rows[g]++;if(j<i){add(mult,chords[g]);old.add(chords[g]);}}
      for(let i=0;i<k;i++){for(const j of B)add(mult,radial[ids[i]][j]);for(let j=0;j<i;j++){const s=sq(pool[ids[i]],pool[ids[j]]);add(mult,s);add(outside,s);}}
      const nn=m+k, c=Number(X.has(centreIndex)), D=rows.map((v,i)=>v?i:-1).filter(g=>g>=0), h=D.length,t=h-m;
      const R=[...mult.values()].filter(v=>v<=nn).length, F=[...mult].filter(([d,v])=>v>nn&&!old.has(d)&&!(c&&d===radius)).length;
      if([...mult.values()].reduce((a,b)=>a+b,0)!==nn*(nn-1)/2)throw Error("pair count");
      const ordinary=D.filter(g=>g===0||((mult.get(chords[g])||0)>nn&&!(c&&chords[g]===radius)));
      for(const g of ordinary)if(rows[g]+(outside.get(chords[g])||0)<m-k+1)throw Error("unallocated frequency");
      if(h-ordinary.length>2*R+2*c)throw Error("exceptional ratio count");
      if((h-2*R-2*c)*(m-k+1)>m*m+k*(k-1))throw Error("old allocation");
      if(2*F*(m-k+1)>k*(k-1))throw Error("new allocation");
      if(2*h<3*m){
        if((m-2*R-2*c)*t>(h+k)*(k-1))throw Error("deficit allocation");
        for(const g of D)for(const j of D)if(!rows[(g+j)%M])throw Error("physical subgroup");
        report.smallRegime++;
      }else report.largeRegime++;
      const spectra = new Map();
      const selected = new Map();
      let I=0;
      for(const id of X) if(id!==centreIndex) {
        const values=new Set(B.map(j=>radial[id][j]));
        spectra.set(id,values);
        const rr=sq(pool[id],center);
        if(!selected.has(rr) || values.size>spectra.get(selected.get(rr)).size) selected.set(rr,id);
        const overlap=[...values].filter(s=>old.has(s)).length;
        I=Math.max(I,overlap);report.oldSpokeComparisons++;
        if(values.size===m)report.nonrepeatingCases++;
      }
      const chosen=[...selected.values()], s=chosen.length;
      for(let j=0;j<s;j++)for(let i=0;i<j;i++) {
        I=Math.max(I,[...spectra.get(chosen[i])].filter(v=>spectra.get(chosen[j]).has(v)).length);
        report.mixedSpokeComparisons++;
      }
      report.maximumLocalOverlap=Math.max(report.maximumLocalOverlap,I);
      const frequent=mult.size-R;
      const singleDouble=4*(k-c)*I+k*(k-1), centreFrequent=Number(c===1&&(mult.get(radius)||0)>nn);
      if(2*(k+1)*(frequent-centreFrequent)>singleDouble)throw Error("one outside-pair pool failed");
      report.singleChargeCases++; if(2*(k+1)*(frequent-centreFrequent)===singleDouble)report.sharpChargeEquality++;
      const half=4*I+k+1-2*frequent;
      if(half<0)throw Error("sharpened all-popular budget");
      if(report.sharpestPopular===null ||half<report.sharpestPopular.slack)report.sharpestPopular={M,m,k,I,frequent,centreFrequent,slack:half};
      const globalCap=2*I+k+1;
      if(frequent>globalCap)throw Error("global canonical popular budget");
      report.globalBudgetCases++;
      if(report.globalBudgetTightest===null ||globalCap-frequent<report.globalBudgetTightest.slack)
        report.globalBudgetTightest={M,m,k,I,frequent,rare:R,total:mult.size,slack:globalCap-frequent};
      const oldF=[...old].filter(v=>(mult.get(v)||0)>nn).length;
      if((k+1)*(oldF-c)>2*(k-c)*I+k*(k-1)/2)throw Error("frequent old mass");
      const union=new Set(chosen.flatMap(id=>[...spectra.get(id)]));
      const uniqueNew=[...union].filter(v=>!old.has(v)).length;
      const selectedSum=chosen.reduce((v,id)=>v+spectra.get(id).size,0);
      if(uniqueNew<selectedSum-(s+s*(s-1)/2)*I)throw Error("Bonferroni");
      if(s){
        report.noncentralConfigurations++;
        const lower=Math.ceil((m-1)/2)+selectedSum-(2+s+s*(s-1)/2)*I-2*c-(k-1);
        if(R<lower)throw Error("sharp old/new rare budget");
        if(report.minimumFullBoundSlack===null || R-lower<report.minimumFullBoundSlack.slack)
          report.minimumFullBoundSlack={M,m,k,centred:c,occupiedOutsideRadii:s,R,observedI:I,lower,slack:R-lower};
      }
      const slack=4*R+6*k+4*c-2-m;
      if(slack<0)throw Error("effective conclusion");
      if(report.minimumSlack===null||slack<report.minimumSlack.slack)report.minimumSlack={M,m,k,R,c,slack};
      report.physicalSets++;report.withCentre+=c;report.irregularBase+=Number(rows.filter(n=>n===m).length!==m);report.atLeastFourOutliers+=Number(k>=4);
    }
  }
  return report;
}

console.log(JSON.stringify(runRegression(),null,2));
