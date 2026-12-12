const seeds=[[[5],[13],[[0,[1,0]],[0,[1,1]],[1,[0,2]],101],[[0,[1,0]],[0,[1,-1]],[1,[0,2]],101]],[[5],[101],[[0,[1,0]],[0,[-1,5]],[1,[3,-3]],11029],[[0,[1,0]],[0,[-1,-5]],[1,[3,-3]],11029]],[[5,13],[17,29],[[0,[1,0]],[0,[0,-24]],[2,[24,-4]],19647917],[[0,[1,0]],[1,[-25,27]],[3,[35,3]],41808769]],[[5,13],[101,109],[[0,[1,0]],[1,[17,47]],[2,[16,-46]],1766585957],[[0,[1,0]],[0,[-51,39]],[1,[57,33]],3022480933]],[[5,13,17],[29,37,41],[[0,[1,0]],[1,[-156,135]],[6,[-170,117]],2050746956506],[[0,[1,0]],[0,[226,46]],[3,[221,-59]],2564793599317]]];
function replay(seeds){
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a};
 const N=([x,y])=>x*x+y*y;
 const prod=ps=>ps.reduce((a,b)=>a*BigInt(b),1n);
 const C=([x,y])=>[x,-y];const M=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
 const sub=([x,y],[u,v])=>[x-u,y-v];
 const rot=ps=>Array.from({length:2**ps.length},(_,j)=>ps.reduce((z,p,k)=>{let x=1;while(!Number.isInteger(Math.sqrt(p-x*x)))x++;let y=Math.sqrt(p-x*x);let f=[BigInt(x*x-y*y),BigInt(2*x*y)];return M(z,(j>>(ps.length-1-k))&1?f:C(f))},[1n,0n]));
 const prime=n=>n>=2&&Array.from({length:Math.floor(Math.sqrt(n))-1},(_,i)=>i+2).every(d=>n%d!==0);
 const mask=(ss,R,ks)=>{let o=new Map;for(let [tag,v] of ss)for(let k of ks)for(let c of [false,true]){let j=c?R.length-1-tag:tag;let z=v.map(BigInt);if(c)z=C(z);z=z.map(x=>x*BigInt(k));for(let i=0;i<4;i++){o.set(j+":"+z.join(","),{tag:j,z,w:M(R[j],z)});z=[-z[1],z[0]]}}return [...o.values()]};
 let results=[],edges=0,certificates=0;
 for(let [pa,pb,fw,rv] of seeds){let P=prod(pa),T=prod(pb),Q=P*T,ra=rot(pa),rb=rot(pb);
  let [a,b,c,L]=fw,[d,e,f,M0]=rv;
  const value=(x,y)=>Q*(N(x.z)+N(y.z))-2n*M(x.w,C(y.w))[0];
  for(let H of [1,2,4,8]){
   const R0=Math.max(...[a,b,c,d,e,f].map(([,v])=>v[0]**2+v[1]**2));let scales=[];for(let k=Math.floor(Math.sqrt(R0))+1;scales.length<H;k++)if(prime(k)&&gcd(BigInt(k),Q)===1n)scales.push(k);
   let variants=[];
   for(let control of [false,true]){const flip=([j,[x,y]])=>[j,[x,-y]];
    let A=mask([a,e,control?flip(f):f],ra,scales),B=mask([d,b,control?flip(c):c],rb,scales);
    if(A.length!==24*H||B.length!==A.length)throw Error("size");
    const labels=new Map;let rows=[[],[]],certs=0;
    for(let x of A){let row=new Map;for(let y of B){let l=value(x,y);if(l<=0n||gcd(l,Q)!==1n)throw Error("label");labels.set(l,(labels.get(l)||0)+1);if(!row.has(l))row.set(l,[]);row.get(l).push(y)}rows[0].push(row)}
    for(let y of B){let row=new Map;for(let x of A){let l=value(x,y);if(!row.has(l))row.set(l,[]);row.get(l).push(x)}rows[1].push(row)}
    let crossRadius=[],minPin=[],maxFiber=[],nontrivialFibers=[];
    for(let side of [0,1]){let ps=side?pa:pb,pp=side?T:P,tt=side?P:T,tar=side?A:B,R2=tar.reduce((m,x)=>N(x.z)>m?N(x.z):m,0n),cr=0,mn=tar.length,mf=0,nf=0;
     for(let row of rows[side]){mn=Math.min(mn,row.size);for(let ys of row.values()){let m=ys.length;mf=Math.max(mf,m);nf+=m>1?1:0;if(new Set(ys.map(y=>N(y.z).toString())).size>1)cr++;
      if(Q**BigInt(m*(m-1)/2)>(4n*R2)**BigInt(m*(m-1)/2)*tt**BigInt(3*Math.floor(m*m/4)))throw Error("plotkin");
      for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){let D=prod(ps.filter((_,k)=>((ys[i].tag^ys[j].tag)>>(ps.length-1-k))&1)),S=tt/D,Z=N(sub(ys[i].w,ys[j].w));
       if(Z===0n||Z%(pp*S**3n)!==0n||Z>4n*R2*tt**2n||Q>4n*R2*D**3n)throw Error("divisibility");
       certs++;
      }
     }}
     crossRadius.push(cr);minPin.push(mn);maxFiber.push(mf);nontrivialFibers.push(nf);
    }
    if(!control){for(let k of scales){for(let [s,t,u,v,rr,ss] of [[a,b,c,L,ra,rb],[d,e,f,M0,rb,ra]]){let X=mask([s],rr,[k]).find(x=>x.tag===s[0]&&x.z[0]===BigInt(s[1][0]*k)&&x.z[1]===BigInt(s[1][1]*k));let Y=mask([t],ss,[k]).find(x=>x.tag===t[0]&&x.z[0]===BigInt(t[1][0]*k)&&x.z[1]===BigInt(t[1][1]*k));let Z=mask([u],ss,[k]).find(x=>x.tag===u[0]&&x.z[0]===BigInt(u[1][0]*k)&&x.z[1]===BigInt(u[1][1]*k));if(value(X,Y)!==BigInt(v)*BigInt(k)**2n||value(X,Z)!==value(X,Y))throw Error("seed")}}}
    let palette=[...labels.keys()].sort((a,b)=>a<b?-1:a>b?1:0);let G=palette.reduce(gcd,0n);
    variants.push({n:A.length,K:labels.size,crossRadius,minPin,maxFiber,nontrivialFibers,certs,scales,gcd:G.toString()});edges+=A.length*B.length;certificates+=certs;
   }
   results.push({pa,pb,H,variants});
  }
 }
 return {edges,certificates,results};
}
console.log(JSON.stringify(replay(seeds),null,2));
