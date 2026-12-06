"use strict";
function insist(ok,m){if(!ok)throw Error(m);}
function generator(q){
  const V=q**3-1;
  for(let U=0;U<q;U++)for(let W=1;W<q;W++)for(let L=0;L<q;L++){
    let reducible=false;
    for(let x=0;x<q;x++)if((x**3-U*x*x-L*x-W)%q===0){reducible=true;break;}
    if(reducible)continue;
    let a=1,b=0,c=0,e=0,S=[];
    do{
      if(b===1&&c===0)S.push(e);
      [a,b,c]=[(W*c)%q,(a+L*c)%q,(b+U*c)%q];e++;
    }while(e<=V&&(a!==1||b!==0||c!==0));
    if(e===V){insist(S.length===q,"wrong logarithm count");return S;}
  }
  throw Error("no primitive cubic");
}
function triples(A){
  const sums=new Set();for(let i=0;i<A.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const h=A[i]+A[j]+A[k];insist(!sums.has(h),"integer mixed collision");sums.add(h);
  }return sums.size;
}
let charts=0,extensions=0,diffs=0,sums=0,upper=0,chain=[0,1,4];
for(const q of [5,7,11,13,17,19,23,29,31,37,43,59]){
  const R=q*q+q+1,S=generator(q),P=[0,...S.map(e=>e%R)],D=new Set();
  for(let i=0;i<P.length;i++)for(let j=0;j<P.length;j++)if(i!==j){
    const d=(P[i]-P[j]+R)%R;insist(d!==0&&!D.has(d),"projective difference repeated");D.add(d);
  }
  insist(D.size===R-1,"incomplete Singer difference system");diffs+=D.size;charts++;
  const starts=[[0],[0,1,4],[0,1,4,13],[1,2,5,14]];
  if(q===5||q===11||q===19)starts.push(chain.slice());
  for(let pos=0;pos<starts.length;pos++) {
    const F=starts[pos],M=Math.max(1,...F),T=2*q+3*M+1,B=2*T+3*q+3*M+1;
    const fresh=S.map(e=>B*(e%R)+T+Math.floor(e/R));
    insist(Math.min(...fresh)>M&&Math.max(...fresh)<B*R,"wrong block span");
    const A=[...F,...fresh].sort((a,b)=>a-b);
    sums+=triples(A);extensions++;upper=Math.max(upper,A.length);
    if(pos===4)chain=A;
  }
}
console.log(JSON.stringify({charts,extensions,diffs,sums,largestRow:upper,nestedRow:chain.length}));
