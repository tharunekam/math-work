function experiment(){
  const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], N=([a,b])=>{const x=a*a+b*b;if(!Number.isSafeInteger(x))throw Error("unsafe norm");return x;};
  const gcd=(a,b)=>{while(b){let c=a%b;a=b;b=c}return a;};
  const weights=(sl,t)=>{let g=sl.map(([a,b])=>[1+a*t,b*t]);return [g,g.map((_,j)=>g.reduce((p,v,k)=>j===k?p:mul(p,v),[1,0]))]};
  function* tuples(qs,difference){let a=[];function* rec(j){if(j===2*qs.length){yield a.slice();return;}let q=qs[j>>1];for(let x=difference?1-q:0;x<q;x++){a.push(x);yield* rec(j+1);a.pop()}}yield*rec(0)}
  const words=qs=>Array.from(tuples(qs,true)).filter(d=>d.reduce((x,y)=>x+y,0)%2!==0&&d.find(x=>x!==0)<0);
  function point(w,d){let x=0,y=0;for(let j=0;j<w.length;j++){const [a,b]=w[j],c=d[2*j],e=d[2*j+1];x+=a*c-b*e;y+=b*c+a*e}return [x,y]}
  function pts(w,qs){let A=[],B=[];for(const d of tuples(qs,false)){(d.reduce((x,y)=>x+y,0)%2?B:A).push(point(w,d))}if(A.length>B.length)A.shift();if(A.length!==B.length||new Set(A.concat(B).map(String)).size!==2*A.length)throw Error("point collision");return [A,B]}
  const digest=D=>{let h=0n;for(const v of Array.from(D).sort((a,b)=>a-b))h=(h*1000003n+BigInt(v))%((1n<<127n)-1n);return h.toString()};
  function evaluate(slopes,qs,t,ws,formal,check=false){
    let [g,w]=weights(slopes,t),Q=g.map(N);
    for(let i=0;i<Q.length;i++){if(Q[i]<=8*(qs[i]-1)**2)return null;for(let j=0;j<i;j++)if(gcd(Q[i],Q[j])!==1)return null}
    let [A,B]=pts(w,qs),P=Q.reduce((a,b)=>a*BigInt(b),1n),R2=Math.max(...A.concat(B).map(N));
    if(BigInt(R2)>=P)return null;
    let D=new Set(ws.map(d=>N(point(w,d))));
    if(D.has(0)||Array.from(D).reduce(gcd,0)!==1)throw Error("nonprimitive");
    let r={slopes,qs,t,Q,n:A.length,K:D.size,formal,ratio:Math.round(1e8*D.size/formal)/1e8,P:String(P),R2:String(R2),hash:check?digest(D):""};
    if(check){
      let E=new Map(),am=0,bm=0,ct=0;
      for(const [x,y] of A){let C=new Map();for(const [u,v] of B){let d=N([x-u,y-v]);C.set(d,(C.get(d)||0)+1);E.set(d,(E.get(d)||0)+1);ct++}for(const c of C.values())am=Math.max(am,c)}
      for(const [u,v] of B){let C=new Map();for(const [x,y] of A){let d=N([x-u,y-v]);C.set(d,(C.get(d)||0)+1)}for(const c of C.values())bm=Math.max(bm,c)}
      if(E.size!==D.size||Array.from(E.keys()).some(x=>!D.has(x))||ct!==A.length*B.length)throw Error("mixed-edge replay");
      let energy=0n;for(const c of E.values())energy+=BigInt(c)**2n;
      Object.assign(r,{a_max:am,b_max:bm,energy:String(energy)});
    }return r;
  }
  const templates=[[[1,1],[1,2],[2,1]],[[1,1],[2,2],[3,3]],[[1,1],[1,3],[3,1]],[[1,1],[2,1],[3,2]],[[1,2],[2,3],[3,1]],[[1,1],[2,-1],[3,1]],[[0,1],[1,1],[2,1]],[[1,1],[2,3],[3,5]],[[1,1],[1,2],[1,3]],[[1,1],[2,2],[2,-1]],[[1,2],[2,1],[3,3]],[[1,1],[2,1],[3,1],[4,1]]];
  const out=[];
  for(const sl of templates)for(const qs of sl.length===3?[[3,3,3],[2,3,4],[3,4,4]]:[[2,2,2,2],[2,2,3,3]]){
    const ws=words(qs),evals=Array.from({length:2*sl.length-1},(_,t)=>weights(sl,t)[1]);
    const formal=new Set(ws.map(d=>evals.map(w=>N(point(w,d))).join(","))).size, rec=[];
    for(let t=1;t<=40;t++){let r=evaluate(sl,qs,t,ws,formal);if(r)rec.push(r)}
    if(!rec.length)continue;
    const best=rec.reduce((a,b)=>b.K<a.K?b:a),last=rec.at(-1);
    for(const r of best.t===last.t?[best]:[best,last])out.push(evaluate(sl,qs,r.t,ws,formal,true));
  }
  return out;
}
console.log(JSON.stringify(experiment()));
