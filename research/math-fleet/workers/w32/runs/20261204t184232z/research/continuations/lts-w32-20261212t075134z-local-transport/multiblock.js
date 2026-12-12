function multi(){
 const M=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], C=([a,b])=>[a,-b], N=([a,b])=>a*a+b*b, S=([a,b],s)=>[a*s,b*s], G=(a,b)=>b===0n?(a<0n?-a:a):G(b,a%b), P=xs=>xs.reduce((a,b)=>a*b,1n), check=(a,m)=>{if(!a)throw Error(m)};
 function isprime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
 function next(p){while(p%4!==1||!isprime(p))p++;return p}
 function factor(p){for(let a=1;a*a<=p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("factor")}
 function factors(n){let z=n,out=[];for(let p=2;p*p<=z;p++)while(z%p===0){out.push(p);z/=p}if(z>1)out.push(z);return out}
 const configs=[],rows=[];
 for(const [b,h] of [[1,2],[2,2],[3,2],[4,2],[5,2],[6,2],[1,3],[2,3],[3,3],[4,3],[5,3],[2,4],[3,4],[4,4]]){
  const ts=[6,8,10,12,18,20].slice(0,b), blocks=ts.map(t=>[[BigInt(2*t),1n],[1n,BigInt(15*t)]]), ns=blocks.map(([a,c])=>N(a)*N(c));
  const active=blocks.flatMap(([a,c])=>[...factors(Number(N(a))),...factors(Number(N(c)))]);check(new Set(active).size===active.length&&active.every(p=>p%4===1&&p!==13&&p!==17),"squarefree blocks");
  const local=blocks.map(([a,c])=>[M(a,c),M(a,C(c))]);let reals=[];
  for(let t=0;t<2;t++){
   function visit(i,w){if(i===b){check(w[0]!==0n,"nonzero");reals.push(w[0]);return}visit(i+1,w);visit(i+1,M(w,local[i][t]));visit(i+1,M(w,C(local[i][t])))}
   visit(0,[1n,0n]);
  }
  const groups=[],buffers=[];let p=1009;
  while(groups.length<h){p=next(p);if(!active.includes(p)&&reals.every(r=>r%BigInt(p)!==0n))groups.push(p);p+=4}
  let k=1000001;while(buffers.length<h+2){k=next(k);if(!active.includes(k)&&!groups.includes(k))buffers.push(k);k+=4}
  const Q=P([...active,...groups,...buffers].map(BigInt));check(Q===P(ns)*P([...groups,...buffers].map(BigInt)),"norm product");
  const conf={b,h,ts,active,groups,buffers,Q:String(Q)};configs.push(conf);
  for(const control of [false,true]){
   let points=[],occ=new Map();
   for(let T=0;T<2**h;T++){
    const R=P(groups.filter((p,i)=>T&(1<<i)).map(BigInt)), parity=T.toString(2).replaceAll("0","").length%2;
    let base=[1n,0n];for(let i=0;i<h;i++){let a=factor(groups[i]);if(T&(1<<((i+1)%h)))a=C(a);base=M(base,a)}
    for(const p of buffers){let a=factor(p);if(parity)a=C(a);base=M(base,a)}
    for(let j=0;j<2;j++){let s=R*(j===0?17n:13n),kind=Number((j===1)!==control),id=2*T+j;
     for(let u=0;u<2**b;u++){let z=base;for(let i=0;i<b;i++){let a=local[i][kind];if(u&(1<<i))a=C(a);z=M(z,a)}
      z=S(z,s);check(N(z)===Q*s*s,"norm");points.push({T,j,kind,id,u,z,s});let word=T+":"+kind+":"+u;occ.set(word,(occ.get(word)||0)+1)
     }
    }
   }
   const n=points.length;check(n===2**(b+h+1)&&new Set(points.flatMap(p=>[p.z.join(),S(p.z,-1n).join()])).size===2*n,"points");
   const pal=new Set(),diag=new Set(),DByLayer=new Map(),groupDiag=new Map(),W=new Map();let minPin=n,maxPin=0,gcd=0n,radius2=0n;
   for(const a of points){let pin=new Set();if(N(a.z)>radius2)radius2=N(a.z);
    for(const d of points){let l=N([a.z[0]+d.z[0],a.z[1]+d.z[1]]);pal.add(l);pin.add(l);gcd=G(gcd,l);
     if(a.id===d.id){diag.add(l);if(!DByLayer.has(a.id))DByLayer.set(a.id,new Set());DByLayer.get(a.id).add(l);
      if(!groupDiag.has(a.T))groupDiag.set(a.T,new Set());groupDiag.get(a.T).add(l);
      const D=a.u^d.u;
      // Every designated block support decodes the mismatch set.
      for(let i=0;i<b;i++)check(G(l,ns[i])===((D&(1<<i))?1n:ns[i]),"block support");
      for(let i=0;i<h;i++){let p=BigInt(groups[i]);check(l%(p*p)===0n?!!(a.T&(1<<i)):!(a.T&(1<<i)),"group support")}
      if(D>0&&(D&(D-1))===0){let i=Math.log2(D),key=a.id+":"+i;if(!W.has(key))W.set(key,new Set());W.get(key).add(l)}
     }
    }
    minPin=Math.min(minPin,pin.size);maxPin=Math.max(maxPin,pin.size)
   }
   let allOverlap=0,singleOverlap=0,maxOverlap=0;for(let T=0;T<2**h;T++){
    let X=DByLayer.get(2*T),Y=DByLayer.get(2*T+1);check(X.size===(3**b+1)/2&&Y.size===X.size,"exact layer palette");let overlap=[...X].filter(l=>Y.has(l)).length;allOverlap+=overlap;maxOverlap=Math.max(maxOverlap,overlap);
    for(let i=0;i<b;i++){let A=W.get(2*T+":"+i),B=W.get((2*T+1)+":"+i);check(A.size===1&&B.size===1,"one witness");if([...A][0]===[...B][0])singleOverlap++}
   }
   check(singleOverlap===(control?0:b*2**h),"singleton overlaps");check([...groupDiag.values()].reduce((s,v)=>s+v.size,0)===diag.size,"tag disjoint");check(gcd===4n,"primitive after scaling");check(radius2<Q*Q,"subperiod");
   rows.push({b,h,control,n,K:pal.size,diag:diag.size,singleOverlap,allOverlap,maxOverlap,minPin,maxPin,maxWeightedOccupancy:Math.max(...occ.values())*2**b,rawGcd:String(gcd),radius2:String(radius2),Q:String(Q),edges:n*n,primitiveAfterHalfScaling:true,subperiod:true});
  }
 }
 return {configs,rows}
}
console.log(JSON.stringify(multi(),null,2));
