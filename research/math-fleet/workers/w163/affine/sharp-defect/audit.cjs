const result = (function audit(){
 const out={fields:[],genericSets:0,multTwoSets:0,genericPositive:0,triangleChecks:0,tetrahedronRows:0,monomialChecks:0};
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const rank=rows=>{let M=new Map();for(let r of rows){while(r){let a=r&-r;if(M.has(a))r^=M.get(a);else{M.set(a,r);break}}}return M.size};
 const choose=(a,k)=>{let out=[];function go(i,b){if(b.length===k){out.push(b);return}for(let j=i;j<=a.length-k+b.length;j++)go(j+1,[...b,a[j]])}go(0,[]);return out};
 const c2=n=>n*(n-1)/2,c3=n=>n*(n-1)*(n-2)/6;
 function info(X,strict=false){
  let n=X.length,dirs=new Map(),planes=new Map(),flats=[];
  const key=(a,b,c)=>[a^b,a^c,b^c].sort((x,y)=>x-y).join(",");
  for(let [a,b] of choose(X,2)){let d=a^b;dirs.set(d,(dirs.get(d)||0)+1)}
  if([...dirs.values()].some(m=>m>2)){assert(!strict,"multiplicity");return null}
  for(let [a,b,c] of choose(X,3)){let t=key(a,b,c);if(!planes.has(t))planes.set(t,{i:planes.size,m:0});planes.get(t).m++;out.triangleChecks++}
  for(let [i,j,k,l] of choose(Array.from({length:n},(_,i)=>i),4))if((X[i]^X[j]^X[k]^X[l])===0)flats.push((1n<<BigInt(i))|(1n<<BigInt(j))|(1n<<BigInt(k))|(1n<<BigInt(l)));
  let q=flats.length,u=[...dirs.values()].filter(m=>m===1).length;
  assert(c2(n)===u+6*q,"pair count");
  assert(planes.size===c3(n)-3*q,"plane count");assert([...planes.values()].every(v=>v.m===1||v.m===4),"plane multiplicity");
  let dirIndex=new Map([...dirs.keys()].map((d,i)=>[d,i]));
  let D=[...planes.keys()].map(t=>t.split(",").reduce((v,a)=>v^(1n<<BigInt(dirIndex.get(+a))),0n));
  let W=choose(X.slice(1),3).map(([b,c,d])=>{let a=X[0];return [key(a,b,c),key(a,b,d),key(a,c,d),key(b,c,d)].reduce((v,t)=>v^(1n<<BigInt(planes.get(t).i)),0n)});
  out.tetrahedronRows+=W.length;
  let r=rank(flats),rd=rank(D),rw=rank(W),delta=planes.size-rd-rw;
  assert(rd===dirs.size-(n-1-r),"direction rank");
  assert(rw===c3(n-1)-q,"tetrahedron rank");
  assert(delta===q-r&&6*delta+u+6*r===c2(n),"exact global slack");
  return {delta,q,r,u,dirs:dirs.size,planes:planes.size};
 }
 let seed=0x36df4819;function rng(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
 for(let mask=1;mask<256;mask++){let X=Array.from({length:8},(_,i)=>i).filter(i=>mask>>i&1);let a=info(X);out.genericSets++;if(a){out.multTwoSets++;if(a.delta)out.genericPositive++}}
 for(let i=0;i<1000;i++){let N=i<500?16:32,X=Array.from({length:N},(_,i)=>i).filter(()=>rng()%8<2);if(!X.length)continue;let a=info(X);out.genericSets++;if(a){out.multTwoSets++;if(a.delta)out.genericPositive++}}
 for(let r=1;r<=6;r++){
  let n=4**r,allowed=0;
  for(let e=0;e<n;e++){
   let digits=Array.from({length:r},(_,j)=>(e>>(2*j))&3), sums=new Set([0]);
   for(let d of digits){let news=new Set();for(let s of sums)for(let k=0;k<4;k++)if((k&d)===k)news.add(s+k);sums=news}
   let good=![...sums].some(s=>s>0&&s%3===0);
   let nonzero=digits.filter(d=>d!==0);let cls=nonzero.length===0||(nonzero.length<=2&&nonzero.every(d=>d===nonzero[0]&&(d===1||d===2)));
   assert(good===cls,"monomial classification");if(good)allowed++;out.monomialChecks++;
  }
  assert(allowed===1+r*(r+1),"code dimension");
 }
 for(let [r,poly] of [[1,7],[2,19],[3,67],[4,283],[5,1033]]){
  let n=4**r;
  function mul(a,b){let z=0;while(b){if(b&1)z^=a;b>>=1;a<<=1;if(a&n)a^=poly}return z}
  function pow(a,k){let z=1;while(k){if(k&1)z=mul(z,a);a=mul(a,a);k>>=1}return z}
  for(let x=1;x<n;x++)assert(pow(x,n-1)===1,"finite field inverse");
  const sub=Array.from({length:n},(_,x)=>x).filter(x=>pow(x,4)===x);assert(sub.length===4,"F4 subfield");
  const f=Array.from({length:n},(_,x)=>pow(x,5));
  const lines=new Set();let derivativeChecks=0,planeSumChecks=0;
  for(let a=1;a<n;a++){
   let fibers=new Map(),H=sub.map(t=>mul(a,t)).sort((x,y)=>x-y);
   for(let x=0;x<n;x++){let d=f[x]^f[x^a];assert(d===(f[a]^mul(a,pow(x,4))^mul(pow(a,4),x)),"derivative identity");if(!fibers.has(d))fibers.set(d,[]);fibers.get(d).push(x);derivativeChecks++}
   assert(fibers.size===n/4,"image");
   for(let L of fibers.values()){
    assert(L.length===4&&L.every(y=>H.includes(y^L[0])),"fiber coset");
    if(a===H[1]){let bits=L.reduce((z,x)=>z|(1n<<BigInt(x)),0n);lines.add(bits);assert(L.reduce((z,x)=>z^f[x],0)===0,"plane sum");planeSumChecks++}
   }
  }
  let L=lines.size,R=rank(lines);
  assert(L===c2(n)/6,"line count");assert(R===n-1-r*(r+1),"line rank");
  let delta=L-R,direct=null;
  if(n<=16){direct=info(f.map((y,x)=>x+n*y),true);assert(direct.delta===delta&&direct.r===R,"direct sharp example")}
  if(n===64){let X=f.map((y,x)=>x+n*y),pm=new Map();for(let [a,b,c] of choose(X,3)){let k=[a^b,a^c,b^c].sort((x,y)=>x-y).join(",");pm.set(k,(pm.get(k)||0)+1);out.triangleChecks++}assert(pm.size===c3(n)-3*L&&[...pm.values()].every(m=>m===1||m===4),"large plane counts")}
  out.fields.push({r,n,L,R,delta,derivativeChecks,planeSumChecks,direct});
 }
 return out;
})();
console.log(JSON.stringify(result));
