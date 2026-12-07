function weightedSymmetryReplay() {
  const polys = new Map(), orders = [5,6,7,8,9,10,11,12,13,14,15,16,18,20,21,22,24,25,26,27,28,30,31];
  const report = {orders, symmetry_weight_tests:0, integer_matrix_tests:0, nonaxial_rows:0, configurations:0, pair_comparisons:0, old_equalities:0, common_row_comparisons:0,
    frequent_old_labels:0, configurations_with_popular_old:0, max_old_targets_odd:0,
    max_old_targets_even:0, max_cross_coincidences_odd:0, max_cross_coincidences_even:0,
    max_signed_coefficient:0, checks:[]};
  function insist(test,field) { if (!test) throw Error(field); }
  function cyclotomic(n) {
    if (polys.has(n)) return polys.get(n);
    let f=Array(n+1).fill(0); f[0]=-1; f[n]=1;
    for (let d=1;d<n;d++) if (!(n%d)) {
      const h=cyclotomic(d), k=h.length-1, out=Array(f.length-k).fill(0);
      for (let a=f.length-1;a>=k;a--) {
        out[a-k]=f[a]; for (let i=0;i<=k;i++) f[a-k+i]-=out[a-k]*h[i];
      }
      insist(f.every(x=>x===0),"cyclotomic monic division"); f=out;
    }
    polys.set(n,f);return f;
  }
  for (const q of orders) {
    const phi=cyclotomic(q), k=phi.length-1, zero=Array(k).fill(0), one=zero.slice();one[0]=1;
    const roots=[one];
    for (let j=1;j<q;j++) {const v=roots[j-1],w=[0,...v];for(let m=0;m<k;m++)w[m]-=w[k]*phi[m];w.pop();roots.push(w);}
    const key=v=>v.join(","), plus=(v,w)=>v.map((c,i)=>c+w[i]), minus=(v,w)=>v.map((c,i)=>c-w[i]);
    const mul=(v,w)=>{
      let u=Array(2*k-1).fill(0);for(let i=0;i<k;i++)if(v[i])for(let j=0;j<k;j++)if(w[j])u[i+j]+=v[i]*w[j];
      for(let i=2*k-2;i>=k;i--)if(u[i])for(let j=0;j<k;j++)u[i-k+j]-=u[i]*phi[j];
      for(let i=0;i<k;i++){report.max_signed_coefficient=Math.max(report.max_signed_coefficient,Math.abs(u[i]));insist(Number.isSafeInteger(u[i]),"integer coefficient");}return u.slice(0,k);
    };
    const bar=v=>{let w=zero.slice();for(let i=0;i<k;i++)if(v[i])for(let j=0;j<k;j++)w[j]+=v[i]*roots[(q-i)%q][j];return w;};
    const nk=key(zero), unit=key(one), ncache=new Map();
    const norm=v=>{let t=key(v);if(!ncache.has(t))ncache.set(t,key(mul(v,bar(v))));return ncache.get(t);};
    const ordCache=new Map();
    const orbit=v=>{let t=key(v);if(!ordCache.has(t))ordCache.set(t,roots.map(z=>key(mul(z,v))).sort()[0]);return ordCache.get(t);};
    for(let a=0;a<7;a++){
      const all=new Map(), add=v=>all.set(key(v),v), B=roots.filter((_,i)=>a!==3||i%4!==2);
      B.forEach(add);if(a!==1)add(zero);
      if(a===0||a===3)roots.forEach(z=>add(plus(one,z)));
      if(a===1||a===3)roots.forEach(z=>add(plus(minus(one,roots[1]),z)));
      if(a===2){for(let i=0;i<q;i+=2){add(plus(roots[i],roots[(i+1)%q]));add(minus(one,roots[i]));}}
      if(a===5)add(plus(one,one));
      if(a===6){add(plus(one,one));add(plus(roots[1],one));}
      if(a===4){roots.forEach((z,i)=>{if(i%3!==2)add(plus(z,z));if(i%3!==1)add(plus(one,mul(z,plus(one,roots[1]))));});}
      const A=[...all.values()], n=A.length,j=B.length, old=new Set();
      for(let i=0;i<j;i++)for(let b=0;b<i;b++)old.add(norm(minus(B[i],B[b])));
      const F=new Map();for(let i=0;i<n;i++)for(let b=0;b<i;b++){const d=norm(minus(A[i],A[b]));F.set(d,(F.get(d)||0)+1);report.pair_comparisons++;}
      const classes=new Map(), ordinary=new Map(), ucount=A.filter(x=>norm(x)===unit).length;
      for(const x of A)if(key(x)!==nk){let o=orbit(x),d=[o,orbit(bar(x))].sort()[0];if(!classes.has(d))classes.set(d,x);ordinary.set(o,1);}
      const g=classes.size,L=q%2?4:23,C=q%2?8:44,tau=ordinary.size,c=A.some(x=>key(x)===nk)?1:0;
      insist(tau<=2*g-1,"dihedral split");
      let oldEdges=0, charged=0, P=0;
      for(const d of old)if(F.get(d)>n){report.frequent_old_labels++;if(d!==unit||!c)P++;}
      if([...old].some(d=>F.get(d)>n))report.configurations_with_popular_old++;
      for(const x of A){if(key(x)===nk||norm(x)===unit)continue;const per=new Map();
        for(const y of A){if(key(y)===nk)continue;const d=norm(minus(x,y));if(old.has(d)){const cos=orbit(y);per.set(cos,(per.get(cos)||0)+1);oldEdges++;}}
        for(const b of per.values()){const attr=q%2?"max_old_targets_odd":"max_old_targets_even";report[attr]=Math.max(report[attr],b);insist(b<=L,"per-coset site bound");}
      }
      for(let i=0;i<n;i++)for(let b=0;b<i;b++){const d=norm(minus(A[i],A[b]));if(old.has(d)&&F.get(d)>n&&(!c||d!==unit)&&(norm(A[i])!==unit||norm(A[b])!==unit))charged++;}
      const kk=n-ucount;
      insist(P*(kk+1)<=charged&&charged<=(kk-c)*(L*tau+c),"physical edge count");
      report.old_equalities+=oldEdges;
      const rows=[...classes.values()].map(x=>{const row=new Map();for(const b of B){const d=norm(minus(x,b));row.set(d,(row.get(d)||0)+1);}return row;});
      for(let i=0;i<g;i++)for(let b=0;b<i;b++){let dot=0;for(const [d,m] of rows[i])dot+=m*(rows[b].get(d)||0);const attr=q%2?"max_cross_coincidences_odd":"max_cross_coincidences_even";report[attr]=Math.max(report[attr],dot);report.common_row_comparisons++;insist(dot<=C,"representative coincidences");}
      const reps=[...classes.values()], types=reps.map(x=>[norm(x)===unit,orbit(x)===orbit(bar(x))?1:2]);
      let U=0,O=0,axes=0;
      for(const [isUnit,s] of types){if(isUnit)U+=s;else O+=s; if(s===2)report.nonaxial_rows++;else axes++;}
      const Lw=q%2?4:22, Cw=2*Lw, diam=key(one.map(a=>4*a));
      const numPopular=[...old].filter(d=>F.get(d)>n&&!(!(q%2)&&(d===unit||d===diam))).length;
      for(const x of A){if(key(x)===nk||norm(x)===unit)continue;const per=new Map();
        for(const y of A){if(key(y)===nk)continue;const d=norm(minus(x,y));if(old.has(d)&&(q%2||d!==diam))per.set(orbit(y),(per.get(orbit(y))||0)+1);}
        for(const h of per.values())insist(h<=Lw,"diameter-removed neighbor cap");}
      insist(2*numPopular*(kk+1)<=(kk-c)*(Lw*(2*U+O)+2*c),"half-charge");
      for(let i=0;i<rows.length;i++){let energy=0;for(const k of rows[i].values())energy+=k*k;
        insist(energy*types[i][1]<=2*j,"axial bound");
        for(let b=0;b<i;b++)if(types[i][0]&&types[b][0])for(const d of rows[i].keys())insist(!rows[b].has(d),"unit classes have disjoint rows");}
      const Z=F.size+1;
      for(const a of [0,1,2,5,7])for(const b of [0,1,2,5,7]) {
        const w=a*U+b*O, ss=2*j*(a*a*U+b*b*O)+Cw*(2*a*b*U*O+b*b*(O*O-O));
        insist(j*j*w*w<=Z*ss,"two weight energy");report.symmetry_weight_tests++;}
      if(j*j>Cw*Z && U && O){
        const z=BigInt(Z),u=BigInt(U),o=BigInt(O),J=BigInt(j),c=BigInt(Cw),gap=J*J-c*z;
        insist(u*o*gap*gap<=(2n*J*z-J*J*u)*(z*(2n*J+c*(o-1n))-J*J*o),"quadratic matrix");report.integer_matrix_tests++;}
      const R=[...F.values()].filter(m=>m<=n).length,D=F.size;
      insist((D+1)*(2*j+C*(g-1))>=j*j*g,"global energy");
      insist((q%2?32:176)*n+2*j*R>=j*(j-1),"linear half survival");
      report.configurations++;report.checks.push([q,a,j,n,g,ucount,old.size,P,R]);
    }
  }
  return report;
}

console.log(JSON.stringify(weightedSymmetryReplay(),null,2));
