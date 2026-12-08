function replay(){
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 const choose=(n,k)=>{if(k<0||k>n)return 0n;let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a};
 function* comps(t,m,p=[]){if(m===1){yield [...p,t];return}for(let i=0;i<=t;i++)yield*comps(t-i,m-1,[...p,i])}
 function* subcounts(a,t,i=0,p=[]){if(i===a.length){if(t===0)yield p;return}for(let x=0;x<=Math.min(t,a[i]);x++)yield*subcounts(a,t-x,i+1,[...p,x])}
 function starts(a,m){let q=a.length,out=[];for(let j=0;j<q;j++){let s=0,ok=true;for(let d=0;d<m;d++){s+=a[(j+d)%q];if(s<=d+1){ok=false;break}}if(ok)out.push(j)}return out}
 function numMissing(a,m){let n=0n;for(let b of subcounts(a,m+1)){if(starts(b,m).length){let w=1n;for(let i=0;i<a.length;i++)w*=choose(a[i],b[i]);n+=w}}return n}
 let patterns=0,witnesses=0,subsets=0n,insideSwaps=0,simplexExtraCases=0,simplexOldPatterns=0,incidenceChecks=0,physicalIncidence=0n;let rows=[];
 for(let m=2;m<=8;m++){
  let row={m,patterns:0,witnesses:0,simplexOld:0,sharpMax:[]};
  for(let a of comps(m+1,m)){
   if(starts(a,m)[0]!==0)continue;
   patterns++;row.patterns++;
   let last=a.findLastIndex(x=>x>0);
   for(let d=0;d<m;d++){let b=a.slice();b[last]--;b[d]++;assert(starts(b,m).includes(0),'inside swap');insideSwaps++}
   for(let q=m+1;q<=m+4;q++){
    let w=[...a,...Array(q-m).fill(1)];
    assert(starts(w,m).length===1&&starts(w,m)[0]===0,'canonical start');
    assert(numMissing(w,m)===1n,'private witness');
    witnesses++;row.witnesses++;subsets+=choose(q+1,m+1);
   }
   for(let d=0;d<=m;d++){
    let w=[...a,0];w[d]++;
    assert((numMissing(w,m)===1n)===(d===m),'simplex exact extension');
    simplexExtraCases++;
   }
  }
  let q=m+1;let maxima=[0n,0n,0n];
  for(let f of comps(q,q)){
   if(starts(f,m).length)continue;
   simplexOldPatterns++;row.simplexOld++;
   let lengths=0;
   for(let j=0;j<q;j++){
    let c=(j+q-1)%q;if(f[c]!==1)continue;
    let sum=0,t=0,ok=true;
    for(let d=0;d<m;d++){sum+=f[(j+d)%q];if(sum<d+1){ok=false;break}if(t===0&&sum===d+1)t=d+1}
    if(ok){assert(t>0,'first return');lengths+=t}
   }
   assert(lengths<=q,'excursion bound');
   for(let L of [q,q+1,q+3]){
    let exact=0n;
    for(let d=0;d<q;d++){
     let w=f.slice();w[d]++;
     let n=numMissing(w,m);
     if(n===1n)exact+=BigInt(L-f[d]);
    }
    let expected=BigInt((L-1)*lengths);
    assert(exact===expected,'simplex exact incidence');
    let li=[q,q+1,q+3].indexOf(L);if(exact>maxima[li])maxima[li]=exact;
    incidenceChecks++;physicalIncidence+=exact;
   }
  }
  for(let i=0;i<3;i++)assert(maxima[i]===BigInt(q*([q,q+1,q+3][i]-1)),'sharp maximum');
  row.sharpMax=maxima.map(String);rows.push(row);
 }
 return {status:'passed',scope:'exact integer regression, not a Lean kernel verdict',patterns,witnesses,representedPhysicalSubsets:String(subsets),insideSwaps,simplexExtraCases,simplexOldPatterns,incidenceChecks,physicalIncidence:String(physicalIncidence),rows};
}
console.log(JSON.stringify(replay(),null,2));
