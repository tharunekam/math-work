"use strict";
function audit(){
  let seed=0x9e3779b9;
  const rand=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
  const bit=i=>1n<<BigInt(i);
  const dot=(a,b)=>{let x=a&b,p=0;while(x){p^=1;x&=x-1n}return p};
  const check=(x,msg)=>{if(!x)throw Error(msg)};
  const pairList=n=>{let a=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)a.push([i,j]);return a};
  const wedge=(x,y,P)=>{let p=0n;for(let k=0;k<P.length;k++){let [i,j]=P[k];if(((x>>i&1)*(y>>j&1))^((x>>j&1)*(y>>i&1)))p|=bit(k)}return p};
  const bform=(B,x,y)=>{let z=0;for(let i=0;i<B.length;i++)if(x&bit(i))z^=dot(B[i],y);return z};
  const qform=(B,x)=>{let z=0;for(let i=0;i<B.length;i++)if(x&bit(i))z^=dot(B[i],x&~(bit(i+1)-1n));return z};
  const addTerm=(B,a,b)=>{for(let i=0;i<B.length;i++){if(a&bit(i))B[i]^=b;if(b&bit(i))B[i]^=a}};
  const decomp=B=>{let R=B.slice(),F=[];while(true){let i=R.findIndex(x=>x!==0n);if(i<0)break;let j=0;while(!(R[i]&bit(j)))j++;let a=R[i],b=R[j];F.push([a,b]);addTerm(R,a,b)}return F};
  const rank=B=>{let R=B.slice(),r=0;for(let j=0;j<B.length;j++){let i=R.findIndex((x,k)=>k>=r&&!!(x&bit(j)));if(i<0)continue;[R[r],R[i]]=[R[i],R[r]];for(let k=r+1;k<R.length;k++)if(R[k]&bit(j))R[k]^=R[r];r++}return r};
  let counts={forms:0,rankChecks:0,pluckerChecks:0,quadraticChecks:0,triangleChecks:0,sharedFeatureChecks:0,flatChecks:0,flatTriangles:0,exhaustiveRankMatrices:0,rankCountBounds:0};
  for(let m=3;m<=7;m++){
    let P=pairList(m),D=P.length,N=1<<m,idx=new Map(P.map(([i,j],k)=>[`${i},${j}`,k])),V=Array.from({length:N},(_,i)=>i);
    const mask=()=>BigInt(rand())&(bit(D)-1n);
    for(let rep=0;rep<40;rep++){
      let s=rep%Math.min(5,Math.floor(D/2)+1),B=Array(D).fill(0n);
      for(let j=0;j<s;j++)addTerm(B,mask(),mask());
      let F=decomp(B);check(2*F.length===rank(B),"symplectic rank");counts.rankChecks++;
      let R=Array(D).fill(0n);for(let [a,b] of F)addTerm(R,a,b);check(R.every((x,i)=>x===B[i]),"decompose");
      let Z=Array(D).fill(0n);
      for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)for(let k=j+1;k<m;k++)for(let l=k+1;l<m;l++)if(rand()&1){
        for(let [[a,b],[c,d]] of [[[i,j],[k,l]],[[i,k],[j,l]],[[i,l],[j,k]]]){
          let u=idx.get(`${a},${b}`),v=idx.get(`${c},${d}`);Z[u]^=bit(v);Z[v]^=bit(u)
        }
      }
      let original=B.map((x,i)=>x^Z[i]),linear=mask(),constant=rand()&1, correction=linear;
      for(let i=0;i<D;i++)for(let [a,b] of F)if((a&bit(i))&&(b&bit(i)))correction^=bit(i);
      let f=p=>constant^dot(linear,p)^qform(original,p);
      let fact=p=>F.reduce((z,[a,b])=>z^(dot(a,p)&dot(b,p)),constant^dot(correction,p));
      let features=p=>F.map(([a])=>dot(a,p)).join("");
      for(let j=0;j<160;j++){
        let x=rand()%N,y=rand()%N,p=wedge(x,y,P);check(qform(Z,p)===0,"Plucker zero");counts.pluckerChecks++;
        check(f(p)===fact(p),"factored label");counts.quadraticChecks++;
        let v=rand()%N,p1=wedge(x,y,P),p2=wedge(y,v,P),p3=wedge(v,x,P),pt=wedge(x^y,x^v,P);check(pt===(p1^p2^p3),"wedge sum");counts.triangleChecks++;
        if(features(p1)===features(p2)&&features(p2)===features(p3)){check(f(pt)===(f(p1)^f(p2)^f(p3)),"shared feature");counts.sharedFeatureChecks++}
      }
      let W=[0],basis=[];
      while(true){
        let x=V.find(x=>!W.includes(x)&&basis.every(y=>F.every(([a])=>dot(a,wedge(x,y,P))===0)));
        if(x===undefined)break;
        W=W.concat(W.map(y=>x^y));basis.push(x);
      }
      check((F.length+1)*basis.length>=m,"dimension");counts.flatChecks++;
      for(let j=0;j<120;j++){
        let x=W[rand()%W.length],y=W[rand()%W.length],z=W[rand()%W.length],p=wedge(x^y,x^z,P);
        check(F.every(([a])=>dot(a,p)===0),"isotropy");
        check(f(p)===(constant^dot(correction,p)),"flat linear");
        check(f(p)===((constant^dot(correction,wedge(x,y,P)))^(constant^dot(correction,wedge(y,z,P)))^(constant^dot(correction,wedge(z,x,P)))),"flat coboundary");counts.flatTriangles++;
      }
      counts.forms++;
    }
  }
  const choose2=n=>n*(n-1)/2;
  for(let D=0;D<=6;D++){
    let P=pairList(D),hist=Array(D+1).fill(0);
    for(let mask=0;mask<2**P.length;mask++){
      let B=Array(D).fill(0n);
      for(let j=0;j<P.length;j++)if(mask>>j&1){let [i,k]=P[j];B[i]^=bit(k);B[k]^=bit(i)}
      let r=rank(B);check(r%2===0,"even rank");hist[r]++;counts.exhaustiveRankMatrices++;
    }
    for(let r=0;r<=D;r++){
      let n=hist.slice(0,r+1).reduce((a,b)=>a+b,0), bound=4*2**(r*(D-r)+choose2(r));
      check(n<=bound,"rank bound");check(choose2(D)-r*(D-r)-choose2(r)===choose2(D-r),"exponent");counts.rankCountBounds++;
    }
  }
  return counts
}
console.log(JSON.stringify(audit(),null,2));
