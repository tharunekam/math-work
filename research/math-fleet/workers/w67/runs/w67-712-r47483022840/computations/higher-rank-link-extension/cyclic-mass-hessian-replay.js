function replay(){
 const fact=n=>{let p=1n;for(let i=2;i<=n;i++)p*=BigInt(i);return p};
 function* comps(t,m,p=[]){if(m===1){yield [...p,t];return}for(let i=0;i<=t;i++)yield*comps(t-i,m-1,[...p,i])}
 function* goodPatterns(m,i=0,left=m+1,p=[]){if(i===m){if(!left)yield p;return}const start=Math.max(0,i+2-(m+1-left));for(let a=start;a<=left;a++)yield*goodPatterns(m,i+1,left-a,[...p,a])}
 const multinom=(a,total)=>{let den=1n;for(let x of a)den*=fact(x);return fact(total)/den};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 let arcOccupancies=0,arcCases=0,representedWordPairs=0n,negativeCuts=0,patternCases=0,gramCases=0,flatCases=0;
 const rows=[];
 for(let m=2;m<=9;m++){
  let hist=Array(m+1).fill(0n),wrap=Array(m).fill(0n),total=0n;
  for(let a of comps(m-1,m)){
   let wt=multinom(a,m-1);total+=wt;arcOccupancies++;
   let S=0,min=Infinity,J=0;for(let i=0;i<m;i++){S+=a[i]-1;if(S<min){min=S;J=i+1}}
   if(S!==-1)throw Error("total");hist[J]+=wt;
   // Unique negative cut: all proper prefix sums nonnegative, full sum -1.
   let neg=[];for(let j=0;j<m;j++){let s=0,ok=true;for(let i=0;i<m;i++){s+=a[(j+i)%m]-1;if(i<m-1&&s<0){ok=false;break}}if(ok)neg.push(j)}
   if(neg.length!==1||neg[0]!==J%m)throw Error("negative cut");negativeCuts++;
   for(let d=1;d<m;d++){
    let b=a.slice();b[0]++;b[d]++;
    let starts=[];for(let j=0;j<m;j++){let s=0,ok=true;for(let i=0;i<m;i++){s+=b[(j+i)%m]-1;if(s<=0){ok=false;break}}if(ok)starts.push(j)}
    if(starts.length!==1)throw Error("positive cut");
    let arc=starts[0]>=1&&starts[0]<=d;if(arc!==(J<=d))throw Error("arc criterion");
    if(arc)wrap[d]+=wt;arcCases++;representedWordPairs+=wt;
   }
  }
  if(total!==BigInt(m)**BigInt(m-1)||hist.slice(1).some(x=>x!==total/BigInt(m)))throw Error("uniform cut");
  for(let d=1;d<m;d++)if(wrap[d]*BigInt(m)!==BigInt(d)*total)throw Error("wrapped weight");
  rows.push({m,unmarkedWords:String(total),negativeCutEach:String(total/BigInt(m)),wrapped:wrap.map(String)});
 }
 for(let m=2;m<=11;m++){
  let r=m+1,P=Array.from(goodPatterns(m)),h=Array(m).fill(0n),uniform=0n;
  const weighted=P.map(a=>[a,multinom(a,r)]);
  for(let [a,w] of weighted){uniform+=w;patternCases++;for(let d=0;d<m;d++){let v=0;for(let i=0;i<m-d;i++)v+=a[i]*(a[i+d]-(d===0?1:0));h[d]+=w*BigInt(v)}}
  let c=BigInt(r*(r-1))*BigInt(m)**BigInt(m-2);
  if(uniform!==BigInt(m)**BigInt(m)||h.some((x,d)=>x!==c*BigInt(m-d)))throw Error("Hessian identity");
  for(let q=m;q<=3*m;q++){
   for(let d=0;d<q;d++){
    let actual=d===0?h[0]:(d<m?h[d]:0n)+(q-d<m?h[q-d]:0n);
    let gram=0;for(let j=0;j<q;j++){let window=Array.from({length:m},(_,i)=>(j+i)%q);if(window.includes(0)&&window.includes(d))gram++}
    if(actual!==c*BigInt(gram))throw Error("Gram identity");gramCases++;
   }
   let g=gcd(m,q);if(m<=8&&g>1){
    let w=Array.from({length:q},(_,i)=>BigInt(1+i%g)),value=0n;
    for(let j=0;j<q;j++)for(let [a,coeff] of weighted){let term=coeff;for(let i=0;i<m;i++)term*=w[(j+i)%q]**BigInt(a[i]);value+=term}
    let sum=w.slice(0,m).reduce((s,x)=>s+x,0n);if(BigInt(m)*value!==BigInt(q)*sum**BigInt(r))throw Error("flat family");flatCases++;
   }
  }
 }
 return {status:"passed",scope:"exact integer replay of all-rank proof identities; not Lean verification",arcOccupancies,arcCases,representedWordPairs:String(representedWordPairs),negativeCuts,patternCases,gramCases,flatCases,rows}
}
console.log(JSON.stringify(replay(),null,2));
