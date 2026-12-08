function regression(){
  let seed=841208, C={donorTriples:0, scalarMoments:0, vectorMoments:0, lowLaws:0, nontrivialCaps:0, chainComparisons:0, chainTupleMass:0, reserveChecks:0, flagLaws:0, nontrivialFlagBounds:0, flagAtoms:0, plantedTriples:0, plantedLabels:0, largeConvolutionChecks:0, triangularChecks:0, triangularNontrivial:0};
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
  const assert=(v,msg)=>{if(!v)throw Error(msg);};
  const key=a=>a.join(",");
  const add=(a,b)=>a.map((x,i)=>x+b[i]);
  const scale=(a,t)=>a.map(x=>x*t);
  const hist=(arr)=>{const m=new Map();for(const [a,w] of arr){const k=key(a);if(m.has(k))m.get(k)[1]+=w;else m.set(k,[a,w]);}return [...m.values()];};
  const conv=(A,B)=>{const m=new Map();for(const [a,u] of A)for(const [b,v] of B){const s=add(a,b),k=key(s);if(m.has(k))m.get(k)[1]+=u*v;else m.set(k,[s,u*v]);}return [...m.values()];};
  const total=h=>h.reduce((a,x)=>a+x[1],0n);
  const energy=h=>h.reduce((a,x)=>a+x[1]*x[1],0n);
  const maxw=h=>h.reduce((a,x)=>a>x[1]?a:x[1],0n);
  const product=ls=>ls.reduce((a,b)=>a*b,1n);
  const det=cols=>{if(cols.length===1)return cols[0][0];if(cols.length===2)return cols[0][0]*cols[1][1]-cols[0][1]*cols[1][0];return cols[0][0]*(cols[1][1]*cols[2][2]-cols[1][2]*cols[2][1])-cols[1][0]*(cols[0][1]*cols[2][2]-cols[0][2]*cols[2][1])+cols[2][0]*(cols[0][1]*cols[1][2]-cols[0][2]*cols[1][1]);};
  function b3(A, counter){const s=new Set();for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){const v=(A[i]+A[j]+A[k]).toString();assert(!s.has(v),"not B3");s.add(v);C[counter]++;} }
  const donors=[7,11,13,17,19].map(p=>{const b=3*p,A=Array.from({length:p},(_,x)=>x+b*(x*x%p)+b*b*(x*x*x%p));b3(A,"donorTriples");return A;});
  function sample(A,n){let a=A.slice();for(let i=0;i<n;i++){let j=i+rand(a.length-i);[a[i],a[j]]=[a[j],a[i]];}return a.slice(0,n);}
  function low(h){const t=total(h),e=energy(h), good=h.filter(x=>x[1]*t<=2n*e),g=total(good);
    assert(2n*g>=t,"low mass");
    for(const [,w] of good)assert(w*t*t<=4n*e*g,"low conditional cap");
    C.lowLaws++;
    const l=t*t/(4n*e);
    if(l>=2n){assert(100n*(l*l-1n)*e*e>=t*t*t*t,"low squared scale");for(const [,w] of good)assert(w*l<=g,"uniform subset cap");C.nontrivialCaps++;}
  }
  function reserve(a,b){let v=conv(a,b);assert(maxw(v)**2n<=energy(a)*energy(b),"reserve CS");C.reserveChecks++;}
  const scalarH=[];
  for(let z=0;z<180;z++){const A=donors[rand(donors.length)],r=1+rand(3),ls=[];let h=[[[0],1n]],Q=1n;for(let i=0;i<r;i++){const s=sample(A,2+rand(Math.min(7,A.length)-1));let a=rand(19)-9;if(!a)a=13;const l=s.map(x=>[[a*x],BigInt(1+rand(7))]);Q*=energy(l);h=conv(h,l);ls.push(l);}
    assert(energy(h)<=BigInt([1,1,2,6][r])*Q,"scalar mixed moment");C.scalarMoments++;low(h);scalarH.push(h);
    if(z%7===0)reserve(ls[0],ls[ls.length-1]);
  }
  for(let z=0;z<90;z++){const r=2+rand(2),A=donors[rand(donors.length)];let h=[[Array(r).fill(0),1n]],Q=1n;for(let t=0;t<3;t++){let cols;do{cols=Array.from({length:r},()=>Array.from({length:r},()=>rand(9)-4));}while(!det(cols));
      for(const v of cols){let l=sample(A,r===3?2:2+rand(2)).map(a=>[scale(v,a),BigInt(1+rand(4))]);Q*=energy(l);h=conv(h,l);}
    }assert(energy(h)<=6n**BigInt(r)*Q,"vector 3-bases");C.vectorMoments++;low(h);
  }
  for(let z=0;z<25;z++)reserve(scalarH[z],scalarH[179-z]);
  function ranks(K){let p=[1n];for(const k of K){const q=Array(p.length+k-1).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<k;j++)q[i+j]+=p[i];p=q;}return p;}
  for(let z=0;z<210;z++){const d=2+rand(3),r=2+rand(2),K=[];let h=[[Array(r).fill(0),1n]];for(let i=0;i<d;i++){let k=2+rand(5);K.push(k);const m=new Map();while(m.size<k){let a=Array.from({length:r},()=>rand(13)-6);m.set(key(a),[a,1n]);}h=conv(h,[...m.values()]);}C.chainTupleMass+=Number(total(h));let p=ranks(K);let sorted=h.map(x=>x[1]).sort((a,b)=>a===b?0:a>b?-1:1);for(let w=1;w<=Math.min(14,sorted.length+1);w++){let ww=Math.min(w,p.length),b=Math.floor((p.length-ww)/2);let rhs=p.slice(b,b+ww).reduce((a,b)=>a+b,0n),lhs=sorted.slice(0,w).reduce((a,b)=>a+b,0n);assert(lhs<=rhs,"vector arbitrary target central ranks");C.chainComparisons++;}
  }
  for(let z=0;z<160;z++){const n=z<25?30+rand(50):2+rand(11),w=Array.from({length:n},()=>z<25?4:1+rand(12)),probs=w.map(()=>2+rand(3));let p=new Map([[0,1n]]);
    for(let i=0;i<n;i++){let q=new Map();for(const [s,a] of p){for(const [t,b] of [[s,4-probs[i]],[s+w[i],probs[i]]])if(b)q.set(t,(q.get(t)||0n)+a*BigInt(b));}p=q;}
    const T=BigInt(w.reduce((a,b)=>a+b,0)),W=BigInt(Math.max(...w)),den=4n**BigInt(n);
    let m=0n,m2=0n,bad=0n,s0=0n;for(const [s,v] of p){let t=BigInt(s);s0+=v;m+=t*v;m2+=t*t*v;if(4n*t<T)bad+=v;}
    assert(s0===den&&2n*m>=T*den,"flag total and mean");assert(4n*(m2*den-m*m)<=W*T*den*den,"flag variance");assert(bad*T<=4n*W*den,"flag bad bound");C.flagLaws++;C.flagAtoms+=p.size;if(4n*W<T)C.nontrivialFlagBounds++;
  }
  for(const n of [3,5,9,16]){const X=[],Y=[],Z=[],B=64n,M=5n;for(let i=0;i<n;i++){let y=B**BigInt(2*i),z=B**BigInt(2*i+1);Y.push(y);Z.push(z);X.push(M*z-y);}b3([...X,...Y,...Z],"plantedTriples");let cnt=0;for(const x of X)for(const y of Y)for(const z of Z){if(x+y-M*z===0n)cnt++;C.plantedLabels++;}assert(cnt===n,"large one-group atom");}
  // Exact large uniform convolution tests; the generous final universal constant is nonvacuous here.
  for(const ks of [[4000,3500],[5000,4000,3000,2000],[6000,5500,5100,4000,4000]]){let h=[1n];for(const k of ks){let q=[],s=0n;for(let j=0;j<h.length+k-1;j++){if(j<h.length)s+=h[j];if(j>=k)s-=h[j-k];q.push(s);}h=q;}let den=product(ks.map(BigInt)),peak=h.reduce((a,b)=>a>b?a:b,0n),V=BigInt(ks[0]*ks[1]+ks.slice(2).reduce((a,b)=>a+b*b,0));assert(V>2000n**2n,"nonvacuous final bound");assert(peak*peak*V<=2000n**2n*den*den,"many-block final bound");C.largeConvolutionChecks++;}
  // Triangular tests: exact conditional products for arbitrary projected coefficients.
  for(let z=0;z<180;z++){
    let A=donors[rand(donors.length)],a=sample(A,3),b=sample(A,4),c=sample(A,3);
    let v=1+rand(7),w=rand(11)-5,u=1+rand(7),l=rand(9)-4,t=1+rand(9);
    let r1=new Set(a.map(x=>v*x));let p1=new Set([...r1].slice(0,1+rand(3)));let hc=hist(c.map(x=>[[t*x],1n]));
    let hb=hist(b.map(x=>[[u*x],1n]));let b2=conv(hb,hc);let j2=[...b2].map(x=>x[0][0]).slice(0,1+rand(4));let set2=new Set(j2);
    let cap2=0;for(const x of a){let k=0;for(const y of b)for(const zz of c)if(set2.has(w*x+u*y+t*zz))k++;cap2=Math.max(cap2,k);}
    let count=0,cap1=0;for(const x of a)if(p1.has(v*x)){cap1++;for(const y of b)for(const zz of c)if(set2.has(w*x+u*y+t*zz))count++;}
    assert(count<=cap1*cap2,"triangular conditional product");C.triangularChecks++;if(cap1*cap2>0&&cap1<a.length&&cap2<b.length*c.length)C.triangularNontrivial++;
  }
  return C;
}
console.log(JSON.stringify(regression()));
