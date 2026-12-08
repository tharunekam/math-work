function audit(){
  let seed=0x9b161ace;function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
  const check=(b,msg)=>{if(!b)throw Error(msg)};
  const pc=x=>{let n=0;for(;x;x&=x-1)n++;return n};
  const parity=x=>pc(x)&1;
  const xor=(p,q)=>{let r=new Set(p);for(const a of q){if(r.has(a))r.delete(a);else r.add(a)}return r};
  const mul=(p,q)=>{let r=new Set();for(const a of p)for(const b of q){let c=a|b;if(r.has(c))r.delete(c);else r.add(c)}return r};
  const val=(p,x)=>{let z=0;for(const a of p)if((x&a)===a)z^=1;return z};
  const mon=(v,d)=>Array.from({length:1<<v},(_,i)=>i).filter(i=>pc(i)<=d);
  const poly=(v,d)=>new Set(mon(v,d).filter(()=>rand(2)));
  const affine=(m,z,l)=>new Set([...(1^parity(z&l)?[0]:[]),...Array.from({length:m},(_,i)=>1<<i).filter(a=>a&l)]);
  function mobius(table,m){let t=table.slice();for(let i=0;i<m;i++)for(let j=0;j<t.length;j++)if(j&(1<<i))t[j]^=t[j^(1<<i)];return new Set(t.flatMap((a,i)=>a?[i]:[]))}
  let counts={formalCases:0,formalTerms:0,formalAssignments:0,actualAnchors:0,actualPairs:0,actualPoints:0,degreeChecks:0,independent:0,ordinary:0,rankChecks:0,nontrivialDimension:0};
  function product(m,R,d,rows,pairs,L,b){
    let p=new Set([0]);let M=pairs.length;
    for(const [i,j,q] of pairs){check([...q].every(v=>pc(v)<=d),"base degree");let f=xor(xor(q,rows[i]),rows[j]);p=mul(p,f)}
    p=mul(p,L);
    for(const a of p){let h=pc(a>>>m),c=pc(a&((1<<m)-1));check(h<=Math.min(R,rows.length,M)&&c<=d*(M-h)+b,"weighted budget");counts.formalTerms++}
    return p
  }
  for(let rep=0;rep<180;rep++){
    let m=2+rand(4),R=rand(5),d=rand(4),s=1+rand(5),b=rand(4);
    let rows=Array.from({length:s},()=>new Set(Array.from({length:R},(_,i)=>1<<(m+i)).filter(()=>rand(2))));
    let pairs=[];for(let i=0;i<s;i++)for(let j=i+1;j<s;j++)pairs.push([i,j,poly(m,d)]);
    let L=poly(m,b),p=product(m,R,d,rows,pairs,L,b);
    for(let x=0;x<(1<<(m+R));x++){let expected=val(L,x);for(const [i,j,q] of pairs)expected&=val(q,x)^val(rows[i],x)^val(rows[j],x);check(val(p,x)===expected,"formal product");counts.formalAssignments++}
    counts.formalCases++
  }
  function wedge(a,b,m){let v=0,h=0;for(let i=0;i<m;i++)for(let j=i+1;j<m;j++,h++)if((((a>>i)&(b>>j))^((a>>j)&(b>>i)))&1)v|=1<<h;return v}
  function span(A,z){let S=new Set([z]);for(const x of A){for(const y of [...S])S.add(y^x^z)}return S}
  function rank(rows){let piv=new Map;for(let v of rows){while(v){let j=v.toString(2).length-1;if(piv.has(j))v^=piv.get(j);else{piv.set(j,v);break}}}return piv.size}
  for(let rep=0;rep<70;rep++){
    let m=3+rand(4),R=2*rand(3),d=1+rand(2),N=1<<m,K=m*(m-1)/2;
    let X=Array.from({length:N},(_,i)=>i).filter(()=>rand(4)!==0);if(!X.length)continue;
    let features=Array.from({length:N},()=>rand(1<<R));
    let Q=new Set([...(rand(2)?[0]:[]),...Array.from({length:K},(_,i)=>1<<i).filter(()=>rand(2))]);
    if(d===2)for(let i=0;i<K;i++)for(let j=i+1;j<K;j++)if(rand(2))Q.add((1<<i)|(1<<j));
    function g(a,b){let z=0;for(let i=0;i<R;i+=2)z^=(((features[a]>>i)&(features[b]>>(i+1)))^((features[b]>>i)&(features[a]>>(i+1))))&1;return z}
    function c(a,b,x){return val(Q,wedge(a^b,a^x,m))^val(Q,0)^g(a,b)^g(a,x)^g(b,x)}
    for(let rep2=0;rep2<Math.min(7,X.length);rep2++){
      let z=X[rand(X.length)];
      for(let independent of [false,true]){
        let A=[z];for(let x of X){if(A.includes(x)||(independent&&span(A,z).has(x)))continue;let ok=true;for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)if(c(A[i],A[j],x))ok=false;if(ok)A.push(x)}
        let t=A.length,M=t*(t-1)/2,b=independent?t-1:Math.floor(Math.log2(t));let target=independent?[...span(A,z)]:A;
        let left=target.filter(x=>x!==z),L=new Set([0]),n=0;
        while(left.length){let mask=0,best=left.length;for(let l=1;l<N;l++){let score=left.filter(x=>parity((x^z)&l)===0).length;if(score<best){best=score;mask=l}}check(best<=Math.floor(left.length/2),"halving");left=left.filter(x=>parity((x^z)&mask)===0);L=mul(L,affine(m,z,mask));n++}
        check(n<=b,"separator degree");
        let rows=A.map(u=>new Set(Array.from({length:R},(_,i)=>1<<(m+i)).filter((_,i)=>(features[u]>>(i^1))&1)));
        let pairs=[];for(let i=0;i<t;i++)for(let j=i+1;j<t;j++){let u=A[i],v=A[j];let q=mobius(Array.from({length:N},(_,x)=>1^val(Q,wedge(u^v,u^x,m))^val(Q,0)^g(u,v)),m);pairs.push([i,j,q]);counts.actualPairs++}
        let p=product(m,R,d,rows,pairs,L,b);
        for(const x of X){let y=x|(features[x]<<m);let actual=val(p,y);check(actual===(x===z?1:0),"delta failure");counts.actualPoints++}
        const masks=mon(m+R,m+R).filter(a=>{let h=pc(a>>>m);return h<=Math.min(R,t,M)&&pc(a& (N-1))<=d*(M-h)+b});
        let vectors=masks.map(a=>X.reduce((v,x,i)=>((a&(x|(features[x]<<m)))===a)?v|(1n<<BigInt(i)):v,0n));let r=rank(vectors);let delta=1n<<BigInt(X.indexOf(z));check(rank([...vectors,delta])===r,"delta not in exact span");counts.rankChecks++;if(r<X.length)counts.nontrivialDimension++;
        counts.actualAnchors++;counts.degreeChecks+=p.size;counts[independent?"independent":"ordinary"]++
      }
    }
  }
  return counts
}
console.log(JSON.stringify(audit()));
