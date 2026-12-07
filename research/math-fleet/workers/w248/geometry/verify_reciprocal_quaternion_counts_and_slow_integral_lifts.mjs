function audit(limit) {
  const root = Math.floor(Math.sqrt(limit + 2));
  const reps = new Uint32Array(limit + 3);
  const xs = new Uint32Array(limit + 1);
  const oriented = new Map(), groups = new Map();
  for (let a = -root; a <= root; ++a)
    for (let b = -root; b <= root; ++b)
      if (a*a + b*b <= limit+2) ++reps[a*a+b*b];
  const mod = (x,n) => (x%n+n)%n;
  const insert = (sets,n,key) => {
    if (!sets.has(n)) sets.set(n,new Set());
    sets.get(n).add(key);
  };
  const eg = (a,b) => b===0 ? [a,1,0] : (([g,x,y]) => [g,y,x-Math.trunc(a/b)*y])(eg(b,a%b));
  for (let a = -root; a <= root; ++a) {
    for (let c = -root; c <= root; ++c) {
      const u=a*a+c*c;
      if (u===0 || u>=limit) continue;
      const [g,x,y]=eg(Math.abs(a),Math.abs(c));
      if (g!==1) continue;
      const b0=-y*Math.sign(c),d0=x*Math.sign(a),s=a*b0+c*d0;
      const bound=Math.sqrt((limit-u)/u),mid=-s/u;
      for(let k=Math.floor(mid-bound)-1;k<=Math.ceil(mid+bound)+1;++k){
        const b=b0+k*a,d=d0+k*c,n=u+b*b+d*d;
        if (n<3||n>limit) continue;
        if(a*d-b*c!==1) throw Error('det');
        ++xs[n];
        const A=a*a+b*b,B=a*c+b*d,D=c*c+d*d;
        if(A+D!==n||A*D-B*B!==1||Math.abs(B)>=n/2||B*B<n-2)throw Error('positive lift at '+n);
        const coords=[[A,B],[-A,-B],[B,-A],[-B,A]];
        // Each of the four signed order-four candidates is encoded by two entries;
        // complete distinct Q8 subgroups have disjoint such four-element sets.
        const keys=coords.map(([v,w])=>mod(v,n)*n+mod(w,n));
        if(new Set(keys).size!==4) throw Error('quaternion element equality at '+n);
        insert(oriented,n,keys[0]);insert(groups,n,Math.min(...keys));
      }
    }
  }
  let eligible=0,totalX=0,totalP=0,totalQ8=0,maxQ8=0,firstMax=0;
  for(let n=3;n<=limit;++n){
    const lower=reps[n-2],upper=reps[n+2],r=lower*upper/(1+(n%2));
    const p=oriented.get(n)?.size??0,g=groups.get(n)?.size??0;
    if(xs[n]!==r||p*4!==r||g*(n===3?16:8)!==r)throw Error('mismatch at '+n);
    if(!r)continue;
    ++eligible;totalX+=r;totalP+=p;totalQ8+=g;
    if(g>maxQ8){maxQ8=g;firstMax=n;}
  }
  return {first:3,last:limit,eligible,integralFactors:totalX,physicalPositiveLifts:totalP,
    representedQuaternionSubgroups:totalQ8,maxRepresentedSubgroups:maxQ8,firstMaximum:firstMax};
}
console.log(JSON.stringify(audit(Number(process.argv[2] || 10000)),null,2));
