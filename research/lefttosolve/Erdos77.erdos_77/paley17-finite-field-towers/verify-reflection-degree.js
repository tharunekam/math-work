'use strict';

function symmetricPoint(){
 const p=11, mod=(x,m)=>(x%m+m)%m,S=new Set([1,2,4,8,9,13,15,16]),edge=(i,j)=>Number(S.has((j-i+17)%17)),W=[2,4,5,3,7,8],sites=[...W,1,6,0],b=[4,4,4,7,7,7,5,0,5],d=9,V=sites.map((_,i)=>i),zero=V.map(()=>0);
 function inv(v,m){v=mod(v,m);for(let x=1;x<m;x++)if(x*v%m===1)return x;throw Error('nonunit');}
 function rref(B){const a=B.map(row=>row.map(x=>mod(x,p))),m=a.length,n=a[0].length;let ri=0,col=[];for(let k=0;k<n;k++){let i=ri;while(i<m&&!a[i][k])i++;if(i===m)continue;[a[i],a[ri]]=[a[ri],a[i]];let u=inv(a[ri][k],p);a[ri]=a[ri].map(v=>u*v%p);for(let j=0;j<m;j++)if(j!==ri){let v=a[j][k];a[j]=a[j].map((x,l)=>mod(x-v*a[ri][l],p));}col.push(k);ri++;if(ri===m)break;}let ker=[];for(let j=0;j<n;j++)if(!col.includes(j)){let v=Array(n).fill(0);v[j]=1;col.forEach((a0,r)=>v[a0]=mod(-a[r][j],p));ker.push(v);}return {rank:ri,col,ker};}
 function Schur(z,m){return [1,-1].flatMap(sign=>{let indices=sign===1?sites:sites.slice(0,8);
  let M=indices.map((i,k)=>indices.map((j,l)=>mod((i===j?b[k]+z[k]:0)+(i===0?2*edge(0,j):j===0?edge(i,0):edge(i,j)+sign*edge(i,17-j)),m)));
  for(let k=0;k<6;k++){let j=k;while(j<6&&M[j][k]%p===0)j++;if(j===6)throw Error('pivot');[M[j],M[k]]=[M[k],M[j]];let u=inv(M[k][k],m);for(let j=k+1;j<M.length;j++)M[k][j]=M[k][j]*u%m;
   for(let i=k+1;i<M.length;i++){let v=M[i][k];for(let j=k+1;j<M.length;j++)M[i][j]=mod(M[i][j]-v*M[k][j],m);}}
  const out=[];for(let i=6;i<M.length;i++)for(let j=i;j<M.length;j++)out.push(M[i][j]);return out;});}
 const t0=Schur(zero,p**3),col=V.map(k=>Schur(V.map(i=>i===k?p:0),p*p).map((x,i)=>mod((x-(t0[i]%(p*p)))/p,p))),L=V.map(i=>col.map(c=>c[i])),left=rref(col),right=rref(L);if(left.rank!==8||right.rank!==8)throw Error('rank');const w=right.ker[0],ell=left.ker[0],dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0);
 const c0=mod(dot(ell,t0.map(v=>v/p)),p),pos=Schur(w.map(x=>p*x),p**3),neg=Schur(w.map(x=>-p*x),p**3),q=mod(dot(ell,pos.map((v,i)=>mod(v+neg[i]-2*t0[i],p**3)/(p*p)))*6,p);const delta=mod(-c0*inv(q,p),p);if(!delta||q===0)throw Error('double chart');return {sites,diagonal:b,linear:L,rank:right.rank,tangent:w,left:ell,mod1331:t0,constant:c0,quadratic:q,delta,piSquared:p*delta};
}

function liftReflection(record, steps=80) {
 const prime=11, p=11n, precision=steps+8, modN=p**BigInt(precision), wrap=a=>(a%modN+modN)%modN;
 const zero=()=>[0n,0n],ii=a=>[wrap(BigInt(a)),0n],add=(a,b)=>[wrap(a[0]+b[0]),wrap(a[1]+b[1])],neg=a=>a.map(x=>wrap(-x)),mul=(a,b)=>[wrap(a[0]*b[0]+22n*a[1]*b[1]),wrap(a[0]*b[1]+a[1]*b[0])],sub=(a,b)=>add(a,neg(b));
 function inv11(x){for(let k=1;k<11;k++)if(x*k%11===1)return k;throw Error('nonunit');}
 function inverse(a){let u=ii(inv11(Number(a[0]%p)));for(let k=1;k<2*precision;k*=2)u=mul(u,sub(ii(2),mul(a,u)));return u;}
 function powPi(i){let a=zero();a[i%2]=wrap(22n**BigInt(Math.floor(i/2)));return a;}
 function digit(a,i){let j=i%2,v=a[j],d=p**BigInt(Math.floor(i/2));if(v%d!==0n)throw Error('earlier digit');let unit=Number(2n**BigInt(Math.floor(i/2))%p);return Number(v/d%p)*inv11(unit)%11;}
 const pi=powPi(1),S=new Set([1,2,4,8,9,13,15,16]),edge=(i,j)=>Number(S.has((j-i+17)%17)), sites=record.sites,base=record.diagonal,V=sites.map((_,i)=>i);
 function residual(y){
  const z=y.map(v=>mul(pi,v));
  const outputs=[1,-1].flatMap(sign=>{const ns=sign===1?sites:sites.slice(0,8);
   const M=ns.map((i,ii0)=>ns.map((j,k)=>{let a=ii(i===0?2*edge(0,j):j===0?edge(i,0):edge(i,j)+sign*edge(i,17-j));return i===j?add(a,add(ii(base[k]),z[k])):a;}));
   for(let k=0;k<6;k++){let i=k;while(i<6&&M[i][k][0]%p===0n)i++;if(i===6)throw Error('nonunit large pivot');[M[i],M[k]]=[M[k],M[i]];let u=inverse(M[k][k]);for(let j=k+1;j<ns.length;j++)M[k][j]=mul(M[k][j],u);
    for(let i=k+1;i<ns.length;i++){let c=M[i][k];for(let j=k+1;j<ns.length;j++)M[i][j]=sub(M[i][j],mul(c,M[k][j]));}}
   const t=[];for(let i=6;i<ns.length;i++)for(let j=i;j<ns.length;j++)t.push(M[i][j]);return t;});
  return outputs.concat([outputs.reduce((a,v,i)=>add(a,mul(ii(record.left[i]),v)),zero())]);
 }
 function echelon(A){let a=A.map(r=>r.slice()),n=0,cs=[];for(let j=0;j<a[0].length;j++){let i=n;while(i<a.length&&!a[i][j])i++;if(i===a.length)continue;[a[i],a[n]]=[a[n],a[i]];let u=inv11(a[n][j]);a[n]=a[n].map(v=>v*u%11);for(let i=0;i<a.length;i++)if(i!==n){let w=a[i][j];a[i]=a[i].map((v,k)=>(v-w*a[n][k]+121)%11);}cs.push(j);n++;if(n===a.length)break;}return {a,cs};}
 let y=record.tangent.map(ii),z=residual(y);const evalRows=echelon(V.map(i=>record.linear.map(r=>r[i]))).cs.concat(9);
 const ds=V.map(i=>{let v=y.slice();v[i]=add(v[i],pi);const r=residual(v);return evalRows.map(k=>digit(sub(r[k],z[k]),k===9?3:2));});
 const J=evalRows.map((_,k)=>ds.map(d=>d[k]));if(echelon(J).cs.length!==9)throw Error('not smooth');
 const corrections=[];
 for(let t=1;t<=steps;t++){
  let r=residual(y);const rhs=evalRows.map(k=>(11-digit(r[k],t+(k===9?2:1)))%11);
  const e=echelon(J.map((u,i)=>u.concat(rhs[i])));let h=e.a.map(v=>v[9]);corrections.push(h);y=y.map((a,i)=>add(a,mul(powPi(t),ii(h[i]))));
 }
 const last=residual(y);for(let k=0;k<9;k++)for(let i=0;i<=steps+1;i++)if(digit(last[k],i)!==0)throw Error('nonzero final Schur coordinate');
 return {relation:'pi^2=22',prime,steps,verifiedSchurPrecision:steps+2,originalResidue:record,
  equationRows:evalRows,jacobian:J,allCorrections:corrections,
  fractionalDigits:y.map(a=>a.map(String)),coefficientRing:'Z/(11^'+precision+')[pi]/(pi^2-22)'};
}

console.log(JSON.stringify(liftReflection(symmetricPoint(),80),null,2));
