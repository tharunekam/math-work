function auditStar(){
 let seed=0x7a25e15;const rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
 const check=(v,s)=>{if(!v)throw Error(s)};
 const pc=x=>{let n=0;for(;x;x&=x-1)n++;return n};
 const xor=(a,b)=>{let r=new Set(a);for(const x of b){if(r.has(x))r.delete(x);else r.add(x)}return r};
 const mul=(a,b)=>{let r=new Set;for(const x of a)for(const y of b){let z=x|y;if(r.has(z))r.delete(z);else r.add(z)}return r};
 const evalp=(p,x)=>{let r=0;for(const a of p)if((x&a)===a)r^=1;return r};
 const poly=(m,d)=>new Set(Array.from({length:1<<m},(_,i)=>i).filter(i=>pc(i)<=d&&rand(2)));
 const one=new Set([0]), equal=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x));
 let stats={symbolicCases:0,degreeTerms:0,strictDegreeImprovements:0,formalPairs:0,nonvacuousCases:0,strictDimensionImprovements:0,highRowDegreeCases:0,anchorChecks:0,extensionChecks:0,actualTriples:0};
 for(let trial=0;trial<240;trial++){
  const m=2+rand(4),R=rand(5),t=1+rand(6),d0=rand(3),d1=rand(5),d=Math.max(d0,d1),b=rand(3);
  const h=Array.from({length:t},()=>[]),rows=Array.from({length:t},()=>xor(poly(m,d1),new Set(Array.from({length:R},(_,j)=>1<<(m+j)).filter(()=>rand(2)))));
  for(let i=0;i<t;i++)for(let j=i+1;j<t;j++){h[i][j]=poly(m,d0);stats.formalPairs++}
  let original=one,reduced=one,isolator=poly(m,b);
  for(let i=0;i<t;i++)for(let j=i+1;j<t;j++)original=mul(original,xor(one,xor(h[i][j],xor(rows[i],rows[j]))));
  for(let i=1;i<t;i++)reduced=mul(reduced,xor(one,xor(h[0][i],xor(rows[0],rows[i]))));
  for(let i=1;i<t;i++)for(let j=i+1;j<t;j++)reduced=mul(reduced,xor(one,xor(h[i][j],xor(h[0][i],h[0][j]))));
  check(equal(original,reduced),"exact Boolean ANF star identity");
  reduced=mul(reduced,isolator);
  for(let v of reduced){let r=pc(v>>>m),x=pc(v&((1<<m)-1));check(r<=Math.min(R,t-1)&&x<=d0*(t-1)*(t-2)/2+d*(t-1-r)+b,"star degree");stats.degreeTerms++}
  if(t>=3&&d1>d0)stats.strictDegreeImprovements++;
  stats.symbolicCases++
 }
 function choose(n,k){if(k<0||k>n)return 0;let x=1;for(let i=1;i<=k;i++)x=x*(n-i+1)/i;return Math.round(x)}
 function V(n,k){let x=0;for(let i=0;i<=Math.min(n,k);i++)x+=choose(n,i);return x}
 function bound(m,R,d0,d1,k,ind,star){const s=k-1,b=ind?s-1:Math.floor(Math.log2(s)),d=Math.max(d0,d1),M=s*(s-1)/2;let v=0;for(let h=0;h<=Math.min(R,star?s-1:Math.min(s,M));h++)v+=choose(R,h)*V(m,(star?d0*(s-1)*(s-2)/2+d*(s-1-h):d*(M-h))+b);return v}
 function wedge(a,b,m){let v=0,k=0;for(let i=0;i<m;i++)for(let j=i+1;j<m;j++,k++)if((((a>>i)&(b>>j))^((a>>j)&(b>>i)))&1)v|=1<<k;return v}
 function span(A,z){let s=new Set([z]);for(const x of A)for(const y of [...s])s.add(y^x^z);return s}
 for(let trial=0;trial<100;trial++){
  const m=5+rand(3),N=1<<m,R=2*rand(2),d0=1+rand(2),d1=1+rand(4),K=m*(m-1)/2;
  const X=Array.from({length:N},(_,i)=>i).filter(()=>rand(8)!==0),q=new Set(Array.from({length:K},(_,i)=>1<<i).filter(()=>rand(2)));
  if(d0===2)for(let i=0;i<K;i++)for(let j=i+1;j<K;j++)if(rand(2))q.add((1<<i)|(1<<j));
  let f=Array.from({length:4},()=>poly(m,d1)),F=Array.from({length:N},()=>rand(1<<R));
  const g=(a,b)=>{let r=0;for(let i=0;i<4;i+=2)r^=(evalp(f[i],a)&evalp(f[i+1],b))^(evalp(f[i+1],a)&evalp(f[i],b));for(let i=0;i<R;i+=2)r^=(((F[a]>>i)&(F[b]>>(i+1)))^((F[b]>>i)&(F[a]>>(i+1))))&1;return r};
  const c=(a,b,x)=>evalp(q,wedge(a^b,a^x,m))^g(a,b)^g(a,x)^g(b,x);
  for(const ind of [true,false]){
   let k=2;while(k<8&&bound(m,R,d0,d1,k+1,ind,true)<X.length)k++;
   if(k<3)continue;
   const newD=bound(m,R,d0,d1,k,ind,true),oldD=bound(m,R,d0,d1,k,ind,false);
   check(newD<X.length&&newD<=oldD,"dimension budget");stats.nonvacuousCases++;if(newD<oldD)stats.strictDimensionImprovements++;if(d1>d0)stats.highRowDegreeCases++;
   let bad=0;
   for(let z of X){
    let A=[z];
    for(let x of X){if(A.includes(x)||(ind&&span(A,z).has(x)))continue;let good=true;for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){stats.actualTriples++;if(c(A[i],A[j],x))good=false}stats.extensionChecks++;if(good)A.push(x);if(A.length>=k)break}
    if(A.length<k){
      // Greedy maximality does not imply absence of a k-clique. It does,
      // however, produce a delta witness, so the bound applies even here.
      bad++;
    }
    stats.anchorChecks++
   }
   check(bad<=newD,"too many bad greedy anchors")
  }
 }
 return stats
}
console.log(JSON.stringify(auditStar()));
