function checkLevel42() {
  const n=42,mod=(x,m)=>(x%m+m)%m,enc=(x,m)=>x.reduce((s,v)=>s*m+v,0);
  function right([a,b,c,d],j,m){if(j===0)return[b,mod(-a,m),d,mod(-c,m)];if(j===1)return[mod(-b,m),a,mod(-d,m),c];if(j===2)return[a,(a+b)%m,c,(c+d)%m];return[a,mod(b-a,m),c,mod(d-c,m)];}
  function makePhase(p,k){const found=new Map(),e=[1,0,0,1],queue=[e];found.set(enc(e,p),0);
    for(let i=0;i<queue.length;i++){const x=queue[i],v=found.get(enc(x,p));for(let j=0;j<4;j++){const y=right(x,j,p),t=enc(y,p),w=mod(v+[-3,3,1,-1][j],k);
      if(found.has(t)){if(found.get(t)!==w)throw Error("phase not a homomorphism");}else{found.set(t,w);queue.push(y);}}}
    if(found.size!==p*(p*p-1))throw Error("phase chart incomplete");return found;}
  const ph2=makePhase(2,2),ph3=makePhase(3,3),points=[];
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++)for(let d=0;d<n;d++)if(mod(a*d-b*c,n)===1)points.push([a,b,c,d]);
  if(points.length!==48384)throw Error("level 42 order");
  const result=[];for(const a2 of [false,true])for(const a3 of ["SL","PSL","C3"])for(const a7 of ["SL","PSL"]){
    const quotient=x=>{const [A,B,C]=[2,3,7].map(p=>x.map(v=>v%p));const z2=a2?ph2.get(enc(A,2)):enc(A,2);
      const z3=a3==="C3"?ph3.get(enc(B,3)):a3==="SL"?enc(B,3):Math.min(enc(B,3),enc(B.map(v=>mod(-v,3)),3));const z7=a7==="SL"?enc(C,7):Math.min(enc(C,7),enc(C.map(v=>mod(-v,7)),7));return (z2*81+z3)*2401+z7;};
    const reps=new Map(),fibres=new Map();for(const x of points){const key=quotient(x);if(!reps.has(key))reps.set(key,x);fibres.set(key,(fibres.get(key)||0)+1);}
    const H=reps.size,ker=points.length/H;if([...fibres.values()].some(w=>w!==ker))throw Error("irregular fibres");
    const next=new Map();for(const [key,x] of reps)next.set(key,Array.from({length:4},(_,j)=>quotient(right(x,j,n))));
    for(const x of points){const vs=next.get(quotient(x));for(let j=0;j<4;j++)if(quotient(right(x,j,n))!==vs[j])throw Error("marking failed to descend");}
    const root=quotient([1,0,0,1]),distance=new Map([[root,0]]),Q=[root],h=[];let i=0;
    while(i<Q.length){const lim=Q.length;h.push(lim-i);while(i<lim){let v=Q[i++];for(const w of next.get(v))if(!distance.has(w)){distance.set(w,h.length);Q.push(w);}}}
    if(distance.size!==H)throw Error("nongenerating");
    let mins=h.map(()=>0),maxs=h.map(()=>0),A=[];let last=0;
    for(const [v,d] of distance){const ds=next.get(v).map(w=>distance.get(w));if(ds.some(e=>Math.abs(d-e)!==1)||(d>0&&!ds.includes(d-1)))throw Error("distance/bipartition");if(ds[2]===d+1&&ds[3]===d+1)mins[d]++;if(ds[2]===d-1&&ds[3]===d-1)maxs[d]++;}
    for(const s of h){last=s-last;A.push(last);}if(A.pop()!==0||A.some(v=>v<0))throw Error("fold");
    function order(j){let v=next.get(root)[j],k=1;while(v!==root){v=next.get(v)[j];k++;}return k;}
    let descent=-1,valley=null;for(let k=0;k<h.length-1;k++){if(h[k]>h[k+1]&&descent<0)descent=k;if(h[k]<h[k+1]&&descent>=0){valley=[descent,k];break;}}
    result.push({a2:a2?"C2":"SL",a3,a7,H,ker,S_order:order(0),T_order:order(2),h,A,mins,maxs,valley});
  }return result;
}

console.log(JSON.stringify(checkLevel42(),null,2));
