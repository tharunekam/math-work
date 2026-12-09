'use strict';
function audit(){
 let seed=0x163c0de; const rnd=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;};
 const bit=(x,i)=>(x>>>i)&1, zero=n=>Array(n).fill(0), eye=n=>Array.from({length:n},(_,i)=>1<<i), xor=(a,b)=>a.map((x,i)=>x^b[i]);
 function rank(rows){let a=rows.slice(),r=0;for(let j=29;j>=0;j--){let k=a.findIndex((x,i)=>i>=r&&bit(x,j));if(k<0)continue;[a[k],a[r]]=[a[r],a[k]];for(let i=0;i<a.length;i++)if(i!==r&&bit(a[i],j))a[i]^=a[r];r++;}return r;}
 const eq=(a,b)=>a.every((x,i)=>x===b[i]), check=(x,msg)=>{if(!x)throw Error(msg);};
 function wedge(a,b,n){return Array.from({length:n},(_,i)=>(bit(a,i)?b:0)^(bit(b,i)?a:0));}
 function fromMask(mask,n){let a=zero(n),k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++,k++)if(bit(mask,k)){a[i]^=1<<j;a[j]^=1<<i;}return a;}
 function comb(forms,mask,n){let a=zero(n);forms.forEach((f,i)=>{if(bit(mask,i))a=xor(a,f);});return a;}
 function syz(forms,alpha,n){for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){let c=0;forms.forEach((f,l)=>{c^=(bit(alpha[l],i)&bit(f[j],k))^(bit(alpha[l],j)&bit(f[k],i))^(bit(alpha[l],k)&bit(f[i],j));});if(c)return false;}return true;}
 function independent(a){let out=[];for(let x of a)if(rank([...out,x])>out.length)out.push(x);return out;}
 let syzTests=0,nonzeroSyz=0,rankBounds=0,supportBounds=0,sharpCases=0,strictExampleMaps=0;
 function inspect(forms,alpha,n){syzTests++;if(!syz(forms,alpha,n))return false;let beta=independent(alpha),t=beta.length;if(!t)return true;nonzeroSyz++;
  let cs=Array.from({length:t},()=>zero(n));alpha.forEach((a,i)=>{let z=0;for(;z<(1<<t);z++){let b=0;beta.forEach((v,j)=>{if(bit(z,j))b^=v;});if(b===a)break;}check(z<(1<<t),'coordinate');cs=cs.map((f,j)=>bit(z,j)?xor(f,forms[i]):f);});
  for(let z=1;z<(1<<t);z++){check(rank(comb(cs,z,n))<=2*t,'rank bound');rankBounds++;}
  check(rank(cs.flat())<=t*(t+3)/2,'support bound');supportBounds++;return true;
 }
 for(let a=1;a<8;a++)for(let b=1;b<8;b++)if(a!==b)for(let x=0;x<8;x++)for(let y=0;y<8;y++)inspect([fromMask(a,3),fromMask(b,3)],[x,y],3);
 for(let t=1;t<=4;t++){
  let n=t*(t+3)/2,alpha=eye(n).slice(0,t),beta=Array.from({length:t},()=>zero(t)),k=t;
  for(let i=0;i<t;i++)for(let j=i;j<t;j++)beta[i][j]=beta[j][i]=1<<k++;
  let forms=beta.map(row=>row.reduce((a,b,j)=>xor(a,wedge(alpha[j],b,n)),zero(n)));
  check(inspect(forms,alpha,n),'sharp syzygy');check(rank(forms.flat())===n,'sharp support');
  for(let z=1;z<(1<<t);z++)check(rank(comb(forms,z,n))===2*t,'sharp scalar rank');
  sharpCases++;
  for(let trial=0;trial<100;trial++){
   let b=Array.from({length:t},()=>zero(t));for(let i=0;i<t;i++)for(let j=i;j<t;j++)b[i][j]=b[j][i]=rnd()&((1<<n)-1);
   let f=b.map(row=>row.reduce((a,x,j)=>xor(a,wedge(alpha[j],x,n)),zero(n)));
   inspect(f,alpha,n);
  }
 }
 let strict=[xor(wedge(1,4,6),wedge(2,8,6)),xor(wedge(1,16,6),wedge(2,32,6))];
 check(rank(strict.flat())===6,'strict support');for(let z=1;z<4;z++)check(rank(comb(strict,z,6))===4,'strict ranks');
 for(let a=0;a<64;a++)for(let b=0;b<64;b++){let ok=inspect(strict,[a,b],6);check(ok===(a===0&&b===0),'strict criterion');strictExampleMaps++;}
 const mul=(a,b)=>a.map(x=>{let out=0;for(let j=0;j<b.length;j++)if(bit(x,j))out^=b[j];return out;});
 const comm=(a,b)=>xor(mul(a,b),mul(b,a)), pow=(a,n)=>{let b=eye(a.length);while(n){if(n&1)b=mul(b,a);a=mul(a,a);n>>=1;}return b;};
 function kron(a,b){let out=[];for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){let x=0;for(let k=0;k<a.length;k++)if(bit(a[i],k))x^=b[j]<<(k*b.length);out.push(x);}return out;}
 function diag(blocks){let out=[],off=0;for(let a of blocks){out.push(...a.map(x=>x<<off));off+=a.length;}return out;}
 function alt(a){return a.every((x,i)=>!bit(x,i)&&a.every((y,j)=>bit(x,j)===bit(y,i)));}
 const J=[2,1],I=[1,2],A=[2,0],B=[0,1],P=[0,2];
 function slot(t,i,x){let a=[1];for(let j=0;j<t;j++)a=kron(a,i===j?x:I);return a;}
 function block(h,t){
  // Even number of projection factors is necessary for selfadjointness: p*=I+p on each factor.
  let nf=t+(t%2),n=1<<nf,m=[1];for(let j=0;j<nf;j++)m=kron(m,J);
  let p=zero(n),es=[];for(let i=0;i<nf;i++)p=xor(p,slot(nf,i,P));
  for(let i=0;i<t;i++)es.push(slot(nf,i,A),slot(nf,i,B));
  let offset=rnd()&((1<<(2*t))-1);p=xor(p,comb(es,offset,n));
  let e=Array.from({length:h},()=>comb(es,rnd()&((1<<(2*t))-1),n));
  return {n,m,p,e};
 }
 function nilBlock(h){return {n:4,m:kron(J,J),p:kron(A,I),e:Array.from({length:h},()=>zero(4))};}
 let families=0,labels=0,centralChecks=0,alternatingChecks=0,supportChecks=0,rankBudgetChecks=0,stableRankChecks=0,quarterSharp=0,conditionalChecks=0,highPolarBlocks=0;
 for(let it=0;it<240;it++){
  let h=2+rnd()%5,N=1<<h,bs=it%5===0?[block(h,3)]:Array.from({length:1+rnd()%4},()=>block(h,1+rnd()%2));if(it%2===0)bs.push(nilBlock(h));
  let n=bs.reduce((a,b)=>a+b.n,0),p=diag(bs.map(b=>b.p)),e=Array.from({length:h},(_,i)=>diag(bs.map(b=>b.e[i]))),m=diag(bs.map(b=>b.m));
  check(n<=28,'bit budget');check(alt(m)&&rank(m)===n,'symplectic');for(let a of [p,...e]){check(alt(mul(m,a)),'alternating operator');alternatingChecks++;}
  let supports=bs.map(()=>0),ranks=[],stable=[],values=bs.map(()=>[]);
  for(let z=0;z<N;z++){
   let a=xor(p,comb(e,z,n)),f=xor(mul(a,a),a);labels++;check(alt(mul(m,f)),'alternating defect');alternatingChecks++;
   for(let g of [p,...e]){check(eq(comm(g,f),zero(n)),'central defect');centralChecks++;}
   let sr=0;
   bs.forEach((b,i)=>{let x=xor(b.p,comb(b.e,z,b.n)),d=xor(mul(x,x),x),r=rank(d);if(r===b.n){supports[i]++;sr+=b.n;values[i].push(1);}else{check(eq(pow(d,b.n),zero(b.n)),'nilpotent block');values[i].push(0);}});
   check(rank(pow(f,n))===sr,'stable rank');stableRankChecks++;ranks.push(rank(f));stable.push(sr);
  }
  let active=0;supports.forEach((s,i)=>{if(s){check(4*s>=N,'quarter support');supportChecks++;active+=bs[i].n;if(4*s===N)quarterSharp++;
   let f=values[i],polar=Array.from({length:h},(_,j)=>Array.from({length:h},(_,k)=>f[(1<<j)^(1<<k)]^f[1<<j]^f[1<<k]^f[0]).reduce((a,b,k)=>a^(b<<k),0)),r=rank(polar);
   if(r>=4)highPolarBlocks++;
   check(Math.abs(N-2*s)*(1<<(r/2))<=N,'quadratic bias');
  }});
  check(N*active<=4*ranks.reduce((a,b)=>a+b,0),'mean rank budget');rankBudgetChecks++;
  let ids=Array.from({length:N},(_,i)=>i).sort((a,b)=>ranks[a]-ranks[b]).slice(0,Math.floor(3*N/4)+1);
  let sum=ids.reduce((a,i)=>a+stable[i],0);
  check((4*ids.length-3*N)*active<=4*sum,'conditional budget');conditionalChecks++;families++;
 }
 return {syzTests,nonzeroSyz,rankBounds,supportBounds,sharpCases,strictExampleMaps,families,labels,centralChecks,alternatingChecks,supportChecks,rankBudgetChecks,stableRankChecks,quarterSharp,conditionalChecks,highPolarBlocks};
}
console.log(JSON.stringify(audit()));
