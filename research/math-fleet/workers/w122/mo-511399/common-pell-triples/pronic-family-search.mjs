 function root(n) {
   if(n<2n)return n;
   let a=1n<<BigInt((n.toString(2).length+1)>>1);
   for(;;){const b=(a+n/a)>>1n;if(b>=a)return a;a=b}
 }
 function factors(n){const result=[];for(let p=3;p*p<=n;p+=2){let q=1;while(n%p===0){n/=p;q*=p}if(q>1)result.push([p,q])}if(n>1)result.push([n,n]);return result}
 function inv(a,m){let b=m,u=1,v=0;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}return ((u%m)+m)%m}
 function squareRoots(n,a){
   let rows=[0],m=1;
   for(const [p,q] of factors(a)){const h=(2*n+1)%q, options=p===5?[0]:[h,q-h];
     rows=rows.flatMap(value=>options.map(k=>value+m*((((k-value)%q+q)%q)*inv(m,q)%q)));m*=q;
   }return rows;
 }
 function parameters(n,epsilon){
   const t=n*(n+1), a=t-1, offset=epsilon===1?3:1, iv=inv(4,a);
   return squareRoots(n,a).map(z=>((z-offset)%a+a)%a*iv%a);
 }
 function exactData(t,j,epsilon){
   t=BigInt(t);const a=t-1n,b=4n*t,r=2n*t-1n,ab=a*b;let x=1n,y=0n,P=r,Q=1n;
   while(j){if(j%2)[x,y]=[x*P+ab*y*Q,x*Q+y*P];j=Math.floor(j/2);if(j)[P,Q]=[P*P+ab*Q*Q,2n*P*Q]}
   epsilon=BigInt(epsilon);const p=x+epsilon*a*y,q=b*y+epsilon*x,u=(a+b)*y*y+2n*epsilon*x*y;
   const w=r*u+p*q, v=a+b+(2n*ab+1n)*u+2n*r*p*q,c=a+b+b*w;
   if(w%a||w*w!==u*v+1n||w<=u*a||w>=a*v)throw Error('four-mark identity');
   return {a,b,c,known:[1n,u,w/a,v]};
 }
 const moduli=[64,9,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311];
 const square=new Map(moduli.map(m=>[m,new Set(Array.from({length:m},(_,i)=>i*i%m))]));

export function fourMarkScan(start,end,periods,height) {
 const stats={models:0,tests:0,modularSurvivors:0,exactExtra:0,maximum:4,maxIndex:0},extras=[];
 for(let n=start;n<=end;n++){
  const t=n*(n+1),a=t-1,b=4*t,r=2*t-1;
  const tables=new Map;
  function residueTable(j,epsilon,m){
   const A=a%m,B=b%m,d=A*B%m,R=r%m;
   let L=1,M=0,P=R,Q=1,k=j;
   while(k){if(k%2)[L,M]=[(L*P+d*M*Q)%m,(L*Q+M*P)%m];k=Math.floor(k/2);if(k)[P,Q]=[(P*P+d*Q*Q)%m,2*P*Q%m]}
   const p=L+epsilon*A*M,q=B*M+epsilon*L,u=(A+B)*M*M+2*epsilon*L*M,w=(R*(u%m)+(p%m)*(q%m))%m;
   const C=((A+B+B*w)%m+m)%m,key=m*512+C;
   if(tables.has(key))return tables.get(key);
   const sq=square.get(m),tab=new Uint8Array(m);
   for(let i=0;i<m;i++) tab[i]=Number(sq.has((((1+A*i)%m)*((1+B*i)%m)%m)*((1+C*i)%m)%m));
   tables.set(key,tab);return tab;
  }
  for(const epsilon of [-1,1])for(const h of parameters(n,epsilon)){
   for(let repeat=0;repeat<periods;repeat++){
    const j=(h||a)+repeat*a;stats.models++;stats.tests+=height-1;stats.maxIndex=Math.max(stats.maxIndex,j);
    let candidates;const known=j<=8?exactData(t,j,epsilon).known.filter(x=>x<=BigInt(height)).map(Number):[1];
    for(const m of moduli){
      const tab=residueTable(j,epsilon,m);
      if(candidates===undefined){candidates=[];for(let x=2;x<=height;x++)if(tab[x%m])candidates.push(x)}
      else{let w=0;for(const x of candidates)if(tab[x%m])candidates[w++]=x;candidates.length=w}
      if(!candidates.length)break;
    }
    for(const x of known)if(x!==1&&!candidates.includes(x))throw Error('lost known mark');
    stats.modularSurvivors+=candidates.length;
    const left=candidates.filter(x=>!known.includes(x));
    if(!left.length)continue;
    const z=exactData(t,j,epsilon);
    const extra=[];
    for(const candidate of left){const x=BigInt(candidate),val=(1n+z.a*x)*(1n+z.b*x)*(1n+z.c*x);if(root(val)**2n===val)extra.push(candidate)}
    if(extra.length){stats.exactExtra+=extra.length;stats.maximum=Math.max(stats.maximum,4+extra.length);extras.push({n,t,epsilon,j,extra})}
   }
  }
 }
 return {start,end,periods,height,stats,extras};
}
export function halfShiftScan(start,end,periods,radius) {
 function unitMod(k,r,d,m){
   let L=1,M=0,P=r%m,Q=k<0?m-1:1;k=Math.abs(k);
   while(k){if(k%2)[L,M]=[(L*P+d*(M*Q%m))%m,(L*Q+M*P)%m];k=Math.floor(k/2);if(k)[P,Q]=[(P*P+d*(Q*Q%m))%m,2*P*Q%m]}
   return [L,M];
 }
 function exactHalf(t,i) {
   const a=BigInt(t-1),b=BigInt(4*t),d=a*b;let L=1n,M=0n,P=BigInt(2*t-1),Q=i<0?-1n:1n;
   for(let k=Math.abs(i);k;k=Math.floor(k/2)){if(k%2)[L,M]=[L*P+d*M*Q,L*Q+M*P];[P,Q]=[P*P+d*Q*Q,2n*P*Q]}
   return {p:L+a*M,q:L+b*M,u:(a+b)*M*M+2n*L*M};
 }
 const stats={models:0,shifts:0,residual:0,extra:0,maximum:4},extras=[];
 for(let n=start;n<=end;n++){
   const t=n*(n+1),a=t-1,b=4*t,r=2*t-1;
   for(const sign of [-1,1])for(const cls of parameters(n,sign))for(let k=0;k<periods;k++){
     const j=(cls||a)+k*a,jj=sign===1?j:-j-1;
     stats.models++;let modelExact;const extra=new Map;
     for(const i of new Set([Math.floor(jj/2),Math.ceil(jj/2)])){
       const candidates=[[],[]];
       for(let ty=0;ty<2;ty++)for(let ell=-radius;ell<=radius;ell++)if(ell)candidates[ty].push(ell);
       stats.shifts+=4*radius;
       for(const m of moduli){
         const A=a%m,B=b%m,d=A*B%m,R=r%m;
         const [L,M]=unitMod(jj,r,d,m),[l,mm]=unitMod(i,r,d,m);
         const S=(3*L+(B+2*A)*M)%m,C=(((t%m)*(S*S%m)-1)%m+m)%m;
         const U=((A+B)*mm*mm+2*l*mm)%m,P=(l+A*mm)%m,Q=(l+B*mm)%m;
         for(let ty=0;ty<2;ty++){
           const pick=ty===0?A:B,other=ty===0?B:A,base=ty===0?P:Q,keep=candidates[ty],squares=square.get(m);
           let end=0;
           for(const ell of keep){
             const e=(ell%m+m)%m,X=(U+2*e*base+pick*(e*e%m))%m;
             if(squares.has(((1+other*X)%m)*((1+C*X)%m)%m))keep[end++]=ell;
           }
           keep.length=end;
         }
         if(!candidates[0].length&&!candidates[1].length)break;
       }
       if(!candidates[0].length&&!candidates[1].length)continue;
       stats.residual+=candidates[0].length+candidates[1].length;
       modelExact??=exactData(t,j,sign);const h=exactHalf(t,i);
       for(let ty=0;ty<2;ty++)for(const ell of candidates[ty]){
         const e=BigInt(ell),pick=ty===0?modelExact.a:modelExact.b,base=ty===0?h.p:h.q;
         const x=h.u+2n*e*base+pick*e*e;if(x<=0n||modelExact.known.includes(x))continue;
         const value=(1n+modelExact.a*x)*(1n+modelExact.b*x)*(1n+modelExact.c*x);
         if(root(value)**2n===value)extra.set(String(x),{x:String(x),i,ty,ell});
       }
     }
     if(extra.size){stats.extra+=extra.size;stats.maximum=Math.max(stats.maximum,4+extra.size);extras.push({n,j,sign,extra:[...extra.values()]});}
   }
 }
 return {start,end,periods,radius,stats,extras};
}
export { root, parameters, exactData, moduli };
