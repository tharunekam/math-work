// Independent exact integer verifier. Run with Node.js. No external packages.
function verify() {
  const fail=(x,msg)=>{if(!x)throw Error(msg)};
  const key=v=>v.join("");
  const norm=v=>{let a=v.map(x=>(x%3+3)%3);let k=a.find(x=>x)||0;return a.map(x=>x*k%3)};
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)%3;
  const P=[];for(let i=1;i<2187;i++){let v=Array.from({length:7},(_,j)=>Math.floor(i/3**(6-j))%3);if(v.find(x=>x)===1)P.push(v)}
  const R=Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>+(i===j))).concat([[1,1,1,1,0,0,0],[0,0,1,2,0,1,1],[0,1,0,2,1,0,2],[0,1,2,0,2,1,0],[1,0,0,2,2,2,0],[1,0,2,0,1,0,1],[1,2,0,0,0,1,2]]);
  const w=[4,4,4,4,4,4,4,2,2,5,5,5,5,5];
  const rk=new Set(R.map(key)), sec=new Set();for(let i=0;i<14;i++)for(let j=i+1;j<14;j++)for(let k of [1,2])sec.add(key(norm(R[i].map((x,l)=>x+k*R[j][l]))));
  fail(R.length===rk.size&&R.every(r=>!sec.has(key(r))),"cap");
  const X=P.filter(p=>!rk.has(key(p))&&!sec.has(key(p)));fail(X.length===897,"domain");
  const idx=new Map(X.map((p,i)=>[key(p),i]));
  const W=P.map(h=>R.reduce((s,r,i)=>s+(dot(h,r)===0?w[i]:0),0));const F=P.filter((p,i)=>W[i]===0);fail(F.length===8,"free");
  const scores=X.map(x=>F.filter(h=>dot(h,x)===0).length);
  const group=[[[0,1,2,3,4,5,6],[1,1,1,1,1,1,1]],[[0,1,3,2,4,6,5],[1,1,1,1,2,2,2]],[[1,0,2,3,4,6,5],[1,1,1,1,2,1,1]],[[1,0,3,2,4,5,6],[1,1,1,1,1,2,2]],[[5,6,2,3,4,0,1],[1,1,1,2,2,1,1]],[[5,6,3,2,4,1,0],[1,1,2,1,1,2,2]],[[6,5,2,3,4,1,0],[1,1,1,2,1,1,1]],[[6,5,3,2,4,0,1],[1,1,2,1,2,2,2]]];
  const rw=new Map(R.map((r,i)=>[key(r),w[i]]));
  const maps=group.map(([p,s])=>{fail(new Set(p).size===7&&p.every(x=>x>=0&&x<7)&&s.every(x=>x===1||x===2),"monomial");let f=x=>{let y=Array(7).fill(0);for(let i=0;i<7;i++)y[p[i]]=s[i]*x[i];return norm(y)};fail(R.every((r,i)=>rw.get(key(f(r)))===w[i]),"weighted symmetry");return X.map(x=>idx.get(key(f(x))))});
  const mapkeys=new Set(maps.map(a=>a.join(",")));fail(mapkeys.size===8&&mapkeys.has(X.map((_,i)=>i).join(",")),"identity");for(let a of maps)for(let b of maps)fail(mapkeys.has(b.map(i=>a[i]).join(",")),"closure");
  const O=[],seen=new Set();for(let i=0;i<X.length;i++){if(seen.has(i))continue;const o=[...new Set(maps.map(m=>m[i]))].sort((a,b)=>a-b);fail(o.every(j=>scores[i]===scores[j]),"score invariance");O.push(o);o.forEach(j=>seen.add(j))}
  fail(O.length===128&&seen.size===897,"orbits");
  // These three points form the other points on a line through residue e_4 (zero-based).
  const L=[[1,1,0,0,0,1,1],[1,1,0,0,1,1,1],[1,1,0,0,2,1,1]];const LI=new Set(L.map(x=>idx.get(key(x))));fail(LI.size===3&&!LI.has(undefined)&&L.every((x,i)=>key(x)===key(norm(L[0].map((a,j)=>a+i*R[4][j])))),"line");
  const cuts=[
    [[[246,44693],[272,44693],[279,44693],[350,44693],[648,44693],[677,44693],[747,44693]],0,[195531,111732,111732,94972,111732,61453]],
    [[[246,54065],[272,7388],[273,77908],[350,7052],[351,45670],[354,8731],[648,58767],[675,3358],[720,13432],[729,672],[902,8563],[963,8563]],2267,[121353,132771,142299,115687,102296,89158]],
    [[[246,77842],[273,75188],[278,7077],[350,9730],[351,72534],[648,24768],[675,2654],[720,6192],[747,5307],[902,885],[963,5307]],0,[115989,147501,137881,114993,97744,98408]],
    [[[29,6777],[246,63947],[273,70068],[350,5466],[351,62963],[648,32137],[675,12789],[720,9947],[747,6449],[837,10931],[902,6777],[963,4154]],820,[115815,148444,132867,115446,98024,96180]],
    [[[29,6570],[246,66011],[273,74591],[278,5411],[350,8425],[351,73354],[648,24735],[675,7420],[678,3246],[720,3788],[837,8889],[902,7652],[963,155]],0,[111683,152022,133722,115249,96775,100301]],
    [[[246,47079],[273,47079],[278,22668],[350,3487],[351,76722],[648,10462],[678,16565],[720,7847],[891,29643],[902,7847],[963,16565]],0,[139494,124455,129032,112685,94377,113993]],
    [[[246,40088],[272,15033],[273,57626],[279,3758],[350,8769],[351,31319],[354,17538],[648,61384],[675,3758],[720,16912],[747,12527],[902,14407],[963,16912]],2819,[128093,119637,138428,120106,104134,86752]]
  ];
  const inequalities=cuts.map(([y,l,c])=>{fail(y.every(([i,v])=>Number.isSafeInteger(v)&&v>0&&i>=0&&i<P.length)&&l>=0&&c.every(v=>Number.isSafeInteger(v)&&v>=0),"signs");let b=l-y.reduce((s,[i,v])=>s+v*Math.max(0,Math.ceil((24-W[i])/3)),0);let deficits=0;for(let o of O){let a=o.length*c[scores[o[0]]]+l*o.filter(i=>LI.has(i)).length-y.reduce((s,[h,v])=>s+v*o.filter(i=>dot(P[h],X[i])===0).length,0);let z=Math.max(0,-a);fail(Number.isSafeInteger(a)&&a+z>=0,"column");deficits+=z}return [b+deficits,c]});
  const survivors=[];let total=0;
  function enumerate(p,n){if(p.length===5){let a=p.concat(n);if(a.reduce((s,x,i)=>s+x*i,0)<64)return;total++;if(inequalities.every(([b,c])=>b+c.reduce((s,x,i)=>s+x*a[i],0)>=0))survivors.push(a);return}for(let k=0;k<=n;k++)enumerate(p.concat(k),n-k)}
  enumerate([],17);fail(total===1332&&survivors.length===118,"coverage "+total+"/"+survivors.length);
  return {candidates:X.length,orbits:O.length,hyperplanes:F.length,inequalities,profiles:total,excluded:total-survivors.length,remaining:survivors.length,columns:cuts.length*O.length,survivors};
}
console.log(JSON.stringify(verify()));
