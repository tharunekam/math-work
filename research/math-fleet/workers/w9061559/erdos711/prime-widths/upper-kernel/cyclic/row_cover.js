"use strict";
const P=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59];
function search(m,k){
  const cap=k-1,bit=Array.from({length:m},(_,j)=>1n<<BigInt(j));
  const A=P.map(p=>Array.from({length:m},(_,t)=>{
    let x=0n;for(let j=0;j<Math.floor(111/p);j++)x|=bit[(t+j*p)%m];return x;
  }));
  function card(x){let n=0;while(x){x&=x-1n;n++;}return n;}
  const lm=A.map(a=>card(a[0]));let visits=0,tries=0;
  for(let h=0;h<=P.length-k;h++){
    const B=A[h][0],r=cap-lm[h];if(r<0)continue;
    let need=k, columns=[];
    for(let i=h;i<P.length;i++){
      if(lm[i]>cap)continue;
      let options=new Map();
      for(const a of A[i]){const t=a&~B,c=card(t);if(c<=r)options.set(t,c);if(c===0)break;}
      if(options.has(0n)){need--;continue;}
      if(options.size)columns.push([...options.entries()].sort((u,v)=>u[1]-v[1]).map(v=>v[0]));
    }
    columns.sort((a,b)=>a.length-b.length);
    const seen=Array.from({length:columns.length},()=>new Map());
    function go(i,n,x){
      visits++;
      if(n<=0)return B|x;
      if(n>columns.length-i)return null;
      const prev=seen[i].get(x);if(prev!==undefined&&prev<=n)return null;
      const c=columns[i];
      for(let t of c){if((t&x)===t){const sol=go(i+1,n-1,x);if(sol!==null)return sol;seen[i].set(x,n);return null;}}
      for(let t of c){const u=x|t;tries++;if(card(u)>r)continue;let v=go(i+1,n-1,u);if(v!==null)return v;}
      if(n<columns.length-i){let v=go(i+1,n,x);if(v!==null)return v;}
      seen[i].set(x,n);return null;
    }
    let sol=go(0,need,0n);
    if(sol!==null){const U=bit.map((z,i)=>(z&sol)?i:-1).filter(y=>y>=0),rows=[];
      for(let i=h;i<P.length;i++){let j=A[i].findIndex(t=>(t&sol)===t);if(j>=0)rows.push([P[i],j]);}
      if(U.length>=k||rows.length<k)throw Error("Invalid solution");return {k,visits,tries,witness:{U,rows:rows.slice(0,k)}};
    }
  }
  return {k,visits,tries,witness:null};
}
function rowCases(m){
 let visits=0,tries=0,witness=null;
 for(let k=2;k<=17;k++){const v=search(m,k);visits+=v.visits;tries+=v.tries;if(v.witness){witness={k,...v.witness};break;}}
 return {m,passes:witness===null,visits,tries,witness};
}
function fullCase(m) {
 const cases=[];for(let k=2;k<=17;k++){const x=search(m,k);cases.push(x);if(x.witness)break;}
 return {m,cases};
}
if(typeof module!=="undefined" && typeof process!=="undefined" && require.main===module){
 let a=process.argv.slice(2);
 if(a[0]==="case"){let m=Number(a[1]);if(!Number.isSafeInteger(m)||m<1||m>1000)throw Error("Use case 1..1000");process.stdout.write(JSON.stringify(fullCase(m))+"\n");}
 else {let [lo,hi]=a.map(Number);if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<1||hi<lo||hi>1000)throw Error("Use MIN MAX");let out=[];for(let m=lo;m<=hi;m++)out.push(rowCases(m));process.stdout.write(JSON.stringify({lo,hi,records:out})+"\n");}
}
