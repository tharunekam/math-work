function audit(){
  let seed=0x711c0de;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  const gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return Math.abs(a)};
  const divs=n=>{let d=[];for(let i=1;i*i<=n;i++)if(n%i===0){d.push(i);if(i*i!==n)d.push(n/i)}return d.sort((a,b)=>a-b)};
  const phi=n=>{let a=n,b=n;for(let p=2;p*p<=b;p++)if(b%p===0){a-=a/p;while(b%p===0)b/=p}if(b>1)a-=a/b;return a};
  const mod=(a,b)=>((a%b)+b)%b;
  const counts={labelFamilies:0,compositeLabels:0,orderedLabelPairs:0,gcdMomentTerms:0,gcdMomentChecks:0,partialGcdSlopes:0,phaseChecks:0,phaseHitChecks:0,divisorOrders:0,exceptionalOrders:0,exactDivisorSums:0,quotientCancellationChecks:0,combinedQuotientChecks:0,harmonicResidueChecks:0,harmonicMajorants:0,overlapFamilies:0,colorPairChecks:0,colorBoundChecks:0,arithmeticFamilies:0,hugeSignedFamilies:0,rows:0,groupRescalingChecks:0,groupMembershipChecks:0,markedPaths:0,fibreChecks:0,diagonalPhaseChecks:0,negativeControls:0,failures:0};
  const ck=(x,msg)=>{if(!x){counts.failures++;throw Error(msg)}};
  let families=[[20,21,23],[25,27,32,49],[49,55,64,81],[8,9,11,13],[35,36,37,41,43]];
  for(let h=0;h<90;h++){let p=8+rand(65),q=[];for(let i=0;i<100&&q.length<5;i++){let a=p+rand(p+1);if(q.every(b=>gcd(a,b)===1))q.push(a)}if(q.length>=2)families.push(q)}
  for(const Q of families){
    counts.labelFamilies++;
    for(const q of Q)if(divs(q).length>2)counts.compositeLabels++;
    for(const q of Q)for(const r of Q)if(r!==q){
      ck(gcd(q,r)===1,"pairwise coprime");counts.orderedLabelPairs++;
      const X=r*(30+rand(150))+rand(r),J=Math.floor(X/r),L=3+rand(20);
      let sum=0;for(let j=1;j<=J;j++){let g=gcd(r*j,q);sum+=g;counts.gcdMomentTerms++;
        if(g>1&&g<q)counts.partialGcdSlopes++;
        if(j<=8){let a=rand(2*q)-q,b=rand(q),h=0;for(let i=0;i<L;i++)if(mod(a+i*r*j,q)===b)h++;
          ck((h-1)*q<=L*g,"composite phase cap");counts.phaseChecks++;counts.phaseHitChecks+=h}
      }
      let identity=divs(q).reduce((s,g)=>s+phi(g)*Math.floor(X/(r*g)),0);
      ck(sum===identity&&sum<=J*divs(q).length,"gcd moment");counts.gcdMomentChecks++;
      let weighted=0,maxTau=0;
      for(let t=1;t<=2*L;t++){
        let N=t*q,ls=divs(N),scaled=0n,upper=0;
        maxTau=Math.max(maxTau,ls.length);
        let avail=divs(r).filter(g=>g>1&&t%g===0).reduce((s,g)=>s+g,0);
        for(const l of ls){let g=gcd(r,l);counts.divisorOrders++;
          ck(t%g===0,"exceptional gcd divides quotient");
          if(g>1){counts.exceptionalOrders++;ck(phi(l)*g*g<=g*l*l,"individual divisor weight");scaled+=BigInt(phi(l)*g*g)*BigInt(N/l)**2n;upper+=g;}
        }
        ck(scaled<=BigInt(ls.length*avail)*BigInt(N)**2n&&upper<=ls.length*avail,"exact exceptional divisor sum");counts.exactDivisorSums++;
        weighted+=(t+L)*upper;
        if(t<=4||t===2*L){
          for(const l of [1,...ls.filter(l=>l>1).slice(-2)]){
            const g=gcd(r,l),period=l/g,JJ=period*(1+rand(3))+rand(period);
            let hist=Array(period).fill(0),v=1;
            if(period>1){do{v=1+rand(period-1)}while(gcd(v,period)!==1)}
            for(let j=1;j<=JJ;j++)hist[mod(v*(r/g)*j,period)]++;
            let max=Math.ceil(JJ/period),sumH=0,weightedH=0;
            for(let b=0;b<period;b++){ck(hist[b]<=max,"slope residue multiplicity");counts.harmonicResidueChecks++;
              let h=b===0?2*t:Math.min(2*t,Math.ceil(period/(2*Math.min(b,period-b))));
              sumH+=h;weightedH+=h*hist[b];
            }
            const cap=2*t+period*(2+Math.ceil(Math.log2(period)));
            ck(sumH<=cap&&weightedH<=max*cap&&max*period<=2*JJ,"harmonic integer majorant");counts.harmonicMajorants++;
          }
        }
      }
      for(const g of divs(r).filter(g=>g>1)){let w=0;for(let t=g;t<=2*L;t+=g)w+=t+L;
        ck(g*w<=6*L*L,"quotient cancellation");counts.quotientCancellationChecks++;
      }
      ck(weighted<=6*L*L*maxTau*(divs(r).length-1),"combined quotient cancellation");counts.combinedQuotientChecks++;
    }
  }
  for(let trial=0;trial<180;trial++){
    let P=10+rand(90),Q=[];for(let q=P;q<=2*P;q++)if(rand(3)===0)Q.push(q);if(Q.length===0)Q=[P];
    const primes=n=>{let a=[];for(let p=2;p<=n;p++)if(n%p===0){a.push(p);while(n%p===0)n/=p}return a};
    let freq=new Map(),colors=[];
    for(const q of Q){for(const p of primes(q))freq.set(p,(freq.get(p)||0)+1);
      let i=colors.findIndex(C=>C.every(r=>gcd(q,r)===1));if(i===-1){colors.push([]);i=colors.length-1}colors[i].push(q)}
    const B=Math.max(...freq.values());counts.overlapFamilies++;
    for(const C of colors)for(let i=0;i<C.length;i++)for(let j=i+1;j<C.length;j++){ck(gcd(C[i],C[j])===1,"coprime color class");counts.colorPairChecks++}
    ck(colors.length<=1+(B-1)*Math.floor(Math.log2(2*P)),"greedy overlap color bound");counts.colorBoundChecks++;
  }
  function geometry(Q,rows,K,H,huge){
    let incidence=new Map();const key=x=>x.toString();
    for(let i=0;i<rows.length;i++){
      let a=rows[i],q=BigInt(a.q);ck(a.d%a.q===0,"designation");
      a.sites=Array.from({length:K},(_,j)=>a.start+BigInt(j*a.d));
      for(let j=0;j<K;j++){let x=a.sites[j],b=mod(a.start,q);ck((x-b)%q===0n&& (x-b)/q===(a.start-b)/q+BigInt(j*(a.d/a.q)),"group rescaling");counts.groupRescalingChecks++;
        let list=incidence.get(key(x))||[];list.push(i);incidence.set(key(x),list)}
      const member=Q.filter(q=>a.d%q===0);let product=member.reduce((s,q)=>s*q,1);ck(a.d%product===0,"coprime group membership product");counts.groupMembershipChecks+=member.length;
    }
    counts.arithmeticFamilies++;counts.rows+=rows.length;if(huge)counts.hugeSignedFamilies++;
    const ids=x=>incidence.get(key(x))||[];
    const gd=(x,q)=>ids(x).filter(i=>rows[i].d%q===0).length;
    let fibres=new Map();
    for(let i=0;i<rows.length;i++){
      let e=rows[i],q=e.q;
      for(let u=0;u<K;u++)for(let w=0;w<K;w++)if(u!==w&&(u+w)%2===0){
        let U=e.sites[u],W=e.sites[w],V=e.sites[(u+w)/2];
        if(ids(U).length<H||ids(V).length<H||ids(W).length<H||2*gd(V,q)>=H||2*gd(W,q)>=H)continue;
        for(const j of ids(U))if(j!==i&&rows[j].q===q){
          let d=rows[j];ck(2n*V-W===U&&mod(V-d.start,BigInt(q))===0n&&mod(W-d.start,BigInt(q))===0n,"marked composite path");
          let f=key(V)+","+key(W)+","+j,rec=fibres.get(f)||{U,W,middle:new Set()};rec.middle.add(i);fibres.set(f,rec);counts.markedPaths++;
        }
      }
    }
    for(const rec of fibres.values()){ck(rec.middle.size<=ids(rec.U).filter(i=>ids(rec.W).includes(i)).length,"true fibre bound");counts.fibreChecks++}
    for(const q of Q){
      let eligible=[...incidence.keys()].map(BigInt).filter(x=>ids(x).length>=H&&2*gd(x,q)<H);
      for(const d of rows.filter(r=>r.q===q)){
        let b=mod(d.start,BigInt(q)),s=eligible.filter(x=>mod(x,BigInt(q))===b);
        let charge=0;for(const e of rows)if(e.d%q!==0)charge+=e.sites.filter(x=>mod(x,BigInt(q))===b).length;
        ck(H*s.length<=2*charge,"diagonal phase charge");counts.diagonalPhaseChecks++;
      }
    }
  }
  for(let t=0;t<80;t++){
    const Q=[20,21,23],K=5+rand(4),huge=t%2===0,base=(huge?(t%4===0?1n:-1n)*10n**45n:0n)+BigInt(rand(99)-49);
    let rows=[{q:20,d:220,start:base},{q:20,d:260,start:base},
      {q:21,d:231,start:base+260n},{q:21,d:273,start:base+260n},
      {q:23,d:253,start:base+520n},{q:23,d:299,start:base+520n},
      {q:21,d:315,start:base},{q:23,d:345,start:base+BigInt(rand(200))}];
    geometry(Q,rows,K,3,huge);
  }
  for(let t=0;t<100;t++){
    const Q=[25,27,32,49],X=250+rand(350),K=3+rand(7),huge=t%5===0,base=huge?-(10n**50n):0n;
    let seen=new Set(),rows=[];
    for(const q of Q)for(let d=q*Math.ceil((Math.floor(X/2)+1)/q);d<=X;d+=q){if(rand(3)!==0&&!seen.has(d)){seen.add(d);rows.push({q,d,start:base+BigInt(rand(3*X)-X)})}}
    if(rows.length)geometry(Q,rows,K,2,huge);
  }
  let hits=0;for(let i=0;i<40;i++)if(i*42%20===0)hits++;
  ck(hits>1+40/20&&hits<=1+40*gcd(42,20)/20,"partial gcd negative control");counts.negativeControls++;
  ck(1%gcd(30,20)!==0,"overlapping label quotient negative control");counts.negativeControls++;
  ck(counts.markedPaths>0&&counts.partialGcdSlopes>0&&counts.compositeLabels>0&&counts.exceptionalOrders>0,"positive coverage");
  return counts;
}
console.log(JSON.stringify(audit(),null,2));
