function experiment(){
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
 const gm=([x,y],[u,v])=>[x*u-y*v,x*v+y*u];
 const norm=([x,y])=>x*x+y*y;
 const gauss=p=>{for(let a=1;a*a<p;a++){let v=Math.sqrt(p-a*a);if(Number.isInteger(v))return [a,v]}throw Error("not split")};
 const prod=(ps)=>ps.reduce((a,b)=>a*b,1);
 const combos=[[0,1],[0,2],[1,2]];
 const histadd=(m,k)=>m.set(k,(m.get(k)||0)+1);
 const out=[];
 for(const ps of [[5,13,17,29,37,41],[5,13,17,101,109,113],[5,13,17,1009,1013,1021]]){
  const tags=combos.flatMap(a=>combos.map(b=>[...a,...b.map(i=>i+3)]));
  const gs=tags.map(t=>t.reduce((z,i)=>gm(z,gauss(ps[i])),[1,0]));
  const coeffs=[[],[]];
  for(let x=-20;x<=20;x++)for(let y=-20;y<=20;y++){
    let k=x*x+y*y;if(k&&ps.every(p=>k%p!==0))coeffs[k%2].push([x,y])
  }
  for(const c of coeffs)c.sort((a,b)=>norm(a)-norm(b)||a[0]-b[0]||a[1]-b[1]);
  for(const q of [1,2,4,8,16,32]){
    let A=gs.map(g=>coeffs[0].slice(0,q).map(z=>gm(g,z))),B=gs.map(g=>coeffs[1].slice(0,q).map(z=>gm(g,z)));
    let af=A.flat(),bf=B.flat(),n=af.length;
    if(new Set([...af,...bf].map(String)).size!==2*n)throw Error("point duplicate");
    let H=new Map(),I=new Map(),X=0,D=0,blocks=[],pairs=0;
    for(let i=0;i<tags.length;i++)for(let j=0;j<tags.length;j++){
      let di=prod(tags[i].filter(t=>tags[j].includes(t)).map(t=>ps[t]));
      let vectors=new Map();
      for(let a of A[i])for(let b of B[j]){
        let v=[a[0]-b[0],a[1]-b[1]],s=norm(v);if(!Number.isSafeInteger(s)||s<=0||s%di)throw Error("norm error");
        X=Math.max(X,s);D=gcd(D,s);histadd(H,s);histadd(vectors,String(v));pairs++;
      }
      let R=Math.max(...vectors.values());blocks.push({di,R,i,j,vectorCount:vectors.size})
    }
    for(let a of af)for(let b of bf){
      let [x,y]=a.map(BigInt),[u,v]=b.map(BigInt);let s=x*x+y*y+u*u+v*v-2n*(x*u+y*v);histadd(I,Number(s))
    }
    if(I.size!==H.size||[...H].some(([k,v])=>I.get(k)!==v)||pairs!==n*n||D!==1)throw Error("histogram/gcd mismatch");
    let E=0n,W=0n,Eweighted=0n,sumR=0;
    for(let a of blocks){sumR+=a.R;for(let b of blocks){
      let l=a.di/gcd(a.di,b.di)*b.di, f=Math.floor(X/l);
      let mult=ps.reduce((z,p)=>z*((l/a.di)%p===0?2:1)*((l/b.di)%p===0?2:1),1);
      E+=BigInt(a.R)*BigInt(b.R)*BigInt(f);
      Eweighted+=BigInt(a.R)*BigInt(b.R)*BigInt(f)*BigInt(mult);
    }}
    W=BigInt(X)*BigInt(sumR)**2n;
    // The raw divisibility overlap energy E is a finite exact sum over
    // all possible norm heights, not a measured distance count.
    out.push({ps,q,n,pairs,palette:H.size,gcd:D,X,blocks:blocks.length,sumR,
      E:E.toString(),Eweighted:Eweighted.toString(),unrestrictedEnergy:W.toString(),
      overlapRatio:Number(E)/Number(W),minDivisor:Math.min(...blocks.map(b=>b.di)),
      maxMultiplicity:Math.max(...H.values()),histogramChecksum:[...H].reduce((a,[s,v])=>(a+BigInt(s)*BigInt(v))%1000000007n,0n).toString(),
      A:af,B:bf,blockData:blocks})
  }
 }
 return out
}
console.log(JSON.stringify(experiment(),null,2));
