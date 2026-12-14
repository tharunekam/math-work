function coreFiberAudit(input) {
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const N=(x,y)=>x*x-x*y+y*y;
  const mod=(x,p)=>((x%p)+p)%p;
  const det=(a,b,c)=>BigInt(b[0]-a[0])*BigInt(c[1]-a[1])-BigInt(b[1]-a[1])*BigInt(c[0]-a[0]);
  const add=(a,b)=>{let d=gcd(a[1],b[1]),n=a[0]*(b[1]/d)+b[0]*(a[1]/d),q=a[1]/d*b[1],g=gcd(n,q);return[n/g,q/g]};
  const ceil=a=>Number((a[0]+a[1]-1n)/a[1]);
  const pack=(R,P,n)=>{let m=1n;while(m<BigInt(n)){let j=m+1n,t=(j-1n)*P-4n*R;if(t>0n&&t*t>16n*R*P)break;m=j}return Number(m)};
  const bound=(L,J,T,old)=>{
    let l=BigInt(L),c=old;
    if(J>4n*l)return 1;
    while(c>2&&49n*BigInt(c)**2n*J>1936n*l)c--;
    if(J>3n*l)c=Math.min(c,2);
    else if(J>2n*l)c=Math.min(c,3);
    else if(J>l)c=Math.min(c,5);
    let chord=c;
    if(T>3n*l)c=Math.min(c,2);
    else while(c>2&&BigInt(c)**3n*T>290n*l)c--;
    return [c,chord]
  };
  let rows=[],summary={masks:0,complete_edges:0,ordered_edges:0,fibers:0,strict_fiber_caps:0,triple_strict_caps:0,signature_pair_checks:0,signature_triple_checks:0,strict_integer_bounds:0,strict_triple_integer_bounds:0};
  for(let i=0;i<input.rows.length;i++)for(let kind of ["control","allowed","core"]){
    let row=input.rows[i],z=row[kind],{ps,n,offsets}=row,P=ps.reduce((a,p)=>a*BigInt(p),1n),R=BigInt(z.R2),M=pack(R,P,n);
    let roots=ps.map(p=>Array.from({length:p},(_,x)=>x).filter(x=>mod(x*x+x+1,p)===0));
    let tags=a=>ps.map((p,j)=>+(mod(a[0]+roots[j][0]*a[1],p)===offsets[j][0])+2*+(mod(a[0]+roots[j][1]*a[1],p)===offsets[j][1]));
    const A=z.A.map(a=>({a,t:tags(a)})),B=z.B.map(a=>({a,t:tags(a)})),palette=new Set();
    let kold=0,kchord=0,knew=0,record={i,kind,n,K:z.K,M,R2:z.R2,strict:0,tripleStrict:0,example:null};
    for(let [pins,targets] of [[A,B],[B,A]])for(let pin of pins){
      let fibers=new Map(),sum0=[0n,1n],sum1=[0n,1n],sum2=[0n,1n];
      for(let b of targets){
        let x=pin.a[0]-b.a[0],y=pin.a[1]-b.a[1],L=((2*x-y)**2+3*y*y)/4;
        if(L<=0||L!==N(x,y)||!Number.isSafeInteger(L))throw Error("norm");
        palette.add(L);if(!fibers.has(L))fibers.set(L,[]);fibers.get(L).push(b);summary.ordered_edges++;
      }
      for(let [L,bs] of fibers){
        summary.fibers++;
        const Q=ps.reduce((a,p)=>L%p?a*BigInt(p):a,1n),J=P*Q,T=P*Q*Q;
        let val=bound(L,J,T,M),[cap,chord]=typeof val==="number"?[val,val]:val;
        if(cap<M){summary.strict_fiber_caps++;record.strict++}
        if(cap<chord){summary.triple_strict_caps++;record.tripleStrict++}
        let coreCount=pin.t.filter(t=>t===3).length,den=2n**BigInt(coreCount),numer=0n;
        let signatures=new Map();
        for(let b of bs){
          let shared=0,words=[0];
          for(let j=0;j<ps.length;j++){
            if(!pin.t[j]||!b.t[j])throw Error("invalid tag");
            let permitted=pin.t[j]===3?[1,2]:[L%ps[j]?(3-pin.t[j]):pin.t[j]];
            if(pin.t[j]===3&&b.t[j]===3)shared++;
            let next=[];
            for(let w of words)for(let t of permitted)if(b.t[j]&t)next.push(w+((t===2?1:0)<<j));
            words=next;
          }
          if(words.length!==2**shared)throw Error("signature multiplicity");
          numer+=2n**BigInt(shared);
          for(let w of words){if(!signatures.has(w))signatures.set(w,[]);signatures.get(w).push(b.a)}
        }
        if(numer>den*BigInt(cap))throw Error("weighted capacity");
        for(let points of signatures.values()){
          if(points.length>cap)throw Error("capacity");
          for(let u=0;u<points.length;u++)for(let v=u+1;v<points.length;v++){
            let d=BigInt(N(points[u][0]-points[v][0],points[u][1]-points[v][1]));
            if(d%J||d<J)throw Error("pair");
            summary.signature_pair_checks++;
            for(let w=v+1;w<points.length;w++){
              let D=det(points[u],points[v],points[w]);if(D<0n)D=-D;
              if(!D||D%T||D>3n*BigInt(L))throw Error("triple");
              summary.signature_triple_checks++;
            }
          }
        }
        sum0=add(sum0,[numer,den*BigInt(M)]);sum1=add(sum1,[numer,den*BigInt(chord)]);sum2=add(sum2,[numer,den*BigInt(cap)]);
        if(cap<chord&&!record.example)record.example={pin:pin.a,L,targets:bs.map(b=>b.a),Q:String(Q),J:String(J),T:String(T),cap,chord,old:M,signatures:[...signatures]};
      }
      if(ceil(sum2)>fibers.size)throw Error("pinned bound");
      kold=Math.max(kold,ceil(sum0));kchord=Math.max(kchord,ceil(sum1));knew=Math.max(knew,ceil(sum2));
    }
    if(palette.size!==z.K||knew>z.K)throw Error("palette");
    Object.assign(record,{old:kold,chord:kchord,new:knew});
    if(knew>kold)summary.strict_integer_bounds++;
    if(knew>kchord)summary.strict_triple_integer_bounds++;
    rows.push(record);summary.masks++;summary.complete_edges+=n*n;
  }
  return {classification:"RESEARCH_ONLY",summary,rows};
}
console.log(JSON.stringify(coreFiberAudit(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
