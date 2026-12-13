function lowSearch(){
  const abs=x=>x<0n?-x:x;
  function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
  const N=a=>a[0]*a[0]+a[1]*a[1];
  const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
  const product=a=>a.reduce(mul,[1n,0n]);
  function factors(n){let a=[];for(let p=2n;p*p<=n;p++){if(n%p===0n){a.push(Number(p));while(n%p===0n)n/=p}}if(n>1n)a.push(Number(n));return a}
  const result=[];
  for(let b=3;b<=5;b++){
    const generic={3:64,4:524,5:3766}[b],rows=[],rejected={};
    const reject=k=>{rejected[k]=(rejected[k]||0)+1};
    for(let T=-250;T<=250;T++){
      const gs=Array.from({length:b},(_,j)=>[BigInt(T-j-1),-BigInt((j+1)**2+1)]),ns=gs.map(N);
      if(gs.some((x,j)=>gcd(...x)!==1n||ns[j]<=1n||ns[j]%2n===0n)){reject("not_primitive_odd");continue}
      if(ns.some((x,j)=>ns.slice(0,j).some(y=>gcd(x,y)!==1n))){reject("not_private");continue}
      const P=ns.reduce((a,x)=>a*x,1n),ws=gs.map((_,j)=>product(gs.filter((_,k)=>j!==k)));
      let A=[],B=[];
      for(let v=0;v<3**b;v++){
        let x=0n,y=0n,c=0,k=v;
        for(let j=b-1;j>=0;j--){const d=k%3;k=Math.floor(k/3);const [u,w]=ws[j];if(d===1){x+=u;y+=w;c++}else if(d===2){x-=w;y+=u;c++}}
        (c%2?B:A).push([x,y]);
      }
      (A.length>B.length?A:B).pop();
      const as=new Set(A.map(x=>x.join(","))),bs=new Set(B.map(x=>x.join(",")));
      if(as.size!==A.length||bs.size!==B.length||A.length!==B.length||[...as].some(x=>bs.has(x))){reject("not_disjoint_injective");continue}
      if([...A,...B].some(x=>N(x)>=P)){reject("not_subperiod");continue}
      let palette=new Set(),maxpin=0;
      for(const [x,y] of A){
        const counts=new Map();
        for(const [u,v] of B){const L=(x-u)**2n+(y-v)**2n;palette.add(L);counts.set(L,(counts.get(L)||0)+1)}
        for(const c of counts.values())if(c>maxpin)maxpin=c;
      }
      let h=0n,d=0n;
      for(const L of [...palette].sort((x,y)=>x<y?-1:x>y?1:0)){h=(h*1000003n+L)%((1n<<127n)-1n);d=gcd(d,L)}
      if(d!==1n)throw Error("primitive spectrum");
      rows.push({T,n:A.length,K:palette.size,P:P.toString(),hash:h.toString(),maxpin,prime_blocks:ns.map(factors)});
    }
    result.push({b,generic,rejected,valid:rows.length,edges:rows.reduce((a,r)=>a+r.n*r.n,0),min_K:Math.min(...rows.map(r=>r.K)),extra_merger_cases:rows.filter(r=>r.K<generic).length,rows});
  }
  return result;
}
console.log(JSON.stringify(lowSearch()));
