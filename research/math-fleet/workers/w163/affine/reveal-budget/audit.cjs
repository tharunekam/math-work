const result = (function audit(){
 const out={starSets:0,starVertices:0,flatMasks:0,slicePairs:0,blocks:0,exactExpectations:0,heavy4:0,heavy5:0,orderChecks:0,globalSets:0,globalPositive:0};
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const pop=x=>{let n=0;while(x){x&=x-1n;n++}return n};
 const rank=rows=>{let M=new Map();for(let r of rows){while(r){let a=r&-r;if(M.has(a))r^=M.get(a);else{M.set(a,r);break}}}return M.size};
 const choose=(a,k)=>{let out=[];function go(i,b){if(b.length===k){out.push(b);return}for(let j=i;j<=a.length-k+b.length;j++)go(j+1,[...b,a[j]])}go(0,[]);return out};
 const flat=X=>choose(X,4).some(t=>t.reduce((a,b)=>a^b,0)===0);
 const isolated=D=>D.some(a=>!D.some(b=>b!==a&&D.includes(a^b)));
 for(let k=1;k<=4;k++)for(let D of choose(Array.from({length:15},(_,i)=>i+1),k)){
  if(k===4)assert(isolated(D),"four star directions");out.starSets++;
  if(k===3&&D.reduce((a,b)=>a^b,0)!==0)assert(isolated(D),"nonflat four");out.starVertices++;
 }
 for(let mask=0;mask<8;mask++){let n=pop(BigInt(mask)), dim=n-(n>0?1:0);assert(3*dim<=2*n,"flat deficit");out.flatMasks++}
 let seed=0x27482d13;function rng(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 function local(S, T, s, idx){
  const ds=[...new Set(choose(S,2).map(([a,b])=>a^b))], j=ds.length, pos=new Map(ds.map((a,i)=>[a,i]));
  const rows=choose(S,3).map(([a,b,c])=>[a^b,a^c,b^c].reduce((r,d)=>r^(1n<<BigInt(pos.get(d))),0n));
  const light=choose(S,2).filter(([a,b])=>T.get(a^b).length===2).length;
  const masks=ds.map(d=>T.get(d).reduce((r,t)=>r|(1n<<BigInt(idx.get(t))),0n));
  if(S.length===4&&light===0)out.heavy4++;
  if(S.length===5&&light===0)out.heavy5++;
  if(j<=10){
   let N=1<<j, f=new Int32Array(N), unions=Array(N).fill(0n);
   for(let m=1;m<N;m++){let b=m&-m,i=31-Math.clz32(b);unions[m]=unions[m^b]|masks[i];let r=BigInt(m);f[m]=pop(r)-rank(rows.map(x=>x&r))}
   for(let i=0;i<j;i++)for(let m=0;m<N;m++)if(m&(1<<i))f[m]-=f[m^(1<<i)];
   let den=1n;for(let k=1;k<=idx.size;k++){let b=BigInt(k);den=den/gcd(den,b)*b}
   let num=0n;for(let m=1;m<N;m++)if(f[m])num+=BigInt(f[m])*(den/BigInt(pop(unions[m])));
   assert(num>=0n&&6n*num<=BigInt(S.length+light)*den,"exact reveal bound");
   if(light===0&&S.length===4)assert(80n*num<=(flat(S)?40n:53n)*den,"heavy four");
   if(light===0&&S.length===5)assert(240n*num<=199n*den,"heavy five");
   out.exactExpectations++;
  }
  return {ds,rows,light};
 }
 function split(B,C){
  let blocks=new Map();for(let b of B)for(let c of C){let s=b^c;if(!blocks.has(s))blocks.set(s,[]);blocks.get(s).push(b)}
  let T=new Map();for(let [s,S] of blocks)for(let a of new Set(choose(S,2).map(([x,y])=>x^y))){if(!T.has(a))T.set(a,[]);T.get(a).push(s)}
  let idx=new Map([...blocks.keys()].map((s,i)=>[s,i])), all=[...T.keys()], ip=new Map(all.map((d,i)=>[d,i]));
  let R=[];let saved=[];let light=0,nonSingle=0;
  for(let [s,S] of blocks){if(S.length<2)continue;nonSingle+=S.length;out.blocks++;
   let z=local(S,T,s,idx);light+=z.light;saved.push(z);
   for(let r of z.rows)R.push(z.ds.reduce((t,d,i)=>t|((r&(1n<<BigInt(i)))?1n<<BigInt(ip.get(d)):0n),0n))
  }
  let d=all.length-rank(R);assert(6*d<=nonSingle+light,"aggregate reveal budget");
  for(let tr=0;tr<3;tr++){let order=saved.slice();for(let i=order.length-1;i>0;i--){let j=rng()%(i+1);[order[i],order[j]]=[order[j],order[i]]}
   let seen=new Set(),sum=0;
   for(let z of order){let mask=z.ds.reduce((r,a,i)=>seen.has(a)?r:r|(1n<<BigInt(i)),0n);sum+=pop(mask)-rank(z.rows.map(r=>r&mask));z.ds.forEach(a=>seen.add(a))}
   assert(d<=sum,"sequential reveal");out.orderChecks++;
  }
  out.slicePairs++;
 }
 function info(X){
  let dirs=new Map(),planes=new Map();let pk=(a,b,c)=>[a^b,a^c,b^c].sort((x,y)=>x-y).join(",");
  for(let [a,b] of choose(X,2))dirs.set(a^b,(dirs.get(a^b)||0)+1);
  for(let [a,b,c] of choose(X,3)){let p=pk(a,b,c);if(!planes.has(p))planes.set(p,planes.size)}
  let D=[...planes.keys()].map(p=>p.split(",").reduce((r,x)=>r^(1n<<BigInt(x)),0n));
  let W=choose(X.slice(1),3).map(([b,c,d])=>{let a=X[0];return [pk(a,b,c),pk(a,b,d),pk(a,c,d),pk(b,c,d)].reduce((r,p)=>r^(1n<<BigInt(planes.get(p))),0n)});
  let delta=planes.size-rank(D)-rank(W), u=[...dirs.values()].filter(x=>x===1).length;
  assert(delta>=0&&6*delta+u<=X.length*(X.length-1)/2,"global bound");out.globalSets++;if(delta)out.globalPositive++;
 }
 for(let a=1;a<16;a++)for(let b=1;b<16;b++){let A=[0,1,2,3].filter(x=>a>>x&1),B=[0,1,2,3].filter(x=>b>>x&1);split(A,B);info(A.concat(B.map(x=>x+4)))}
 for(let i=0;i<600;i++){let N=i<250?8:16;let A=Array.from({length:N},(_,j)=>j).filter(()=>rng()%4<2), B=Array.from({length:N},(_,j)=>j).filter(()=>rng()%4<2);if(!A.length||!B.length)continue;split(A,B);info(A.concat(B.map(x=>x+N)))}
 // Dense repeated-sum cases and sparse affine-dependent cases.
 for(let i=0;i<100;i++){let A=Array.from({length:16},(_,j)=>j).filter(()=>rng()%5<3),B=Array.from({length:16},(_,j)=>j).filter(()=>rng()%5<3);if(A.length&&B.length)split(A,B)}
 return out;
})();
console.log(JSON.stringify(result));
