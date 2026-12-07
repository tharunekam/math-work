function testBilateralSources(){
 let seed=712661;const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>5)%n;
 let graphs=0,stars=0,mixed=0,squares=0,charges=0,approvedDeletions=0,priceTests=0,countTests=0,bilateralChecks=0;
 for(let z=0;z<2400;z++){
  let n=2+rand(9),m=2+rand(9),A=Array.from({length:n},()=>1+rand(13)),B=Array.from({length:m},()=>1+rand(13)),t=1+rand(40);
  let star=z%2===0,limits=Array.from({length:n},()=>rand(m+1));
  let edge=Array.from({length:n},(_,a)=>Array.from({length:m},(_,b)=>star&&a!==0&&b!==0?Number(b>=limits[a]):rand(2)));
  const faces=new Set();
  for(let a=0;a<n;a++)for(let c=a+1;c<n;c++)for(let i=0;i<m;i++)if(!edge[a][i]&&edge[c][i])for(let j=0;j<m;j++)if(edge[a][j]&&!edge[c][j]){
   let opts=[`A ${a} ${i} ${c}`,`A ${c} ${j} ${a}`,`B ${i} ${c} ${j}`,`B ${j} ${a} ${i}`];if(star)opts=opts.filter(s=>s.split(" ")[1]==="0");if(!opts.length)throw Error("missing designated source");faces.add(opts[rand(opts.length)]);squares++;}
  let M=0,MA=0,MB=0;for(const f of faces){let [type,...p]=f.split(" "),[u,b,v]=p.map(Number);if(type==="A"){M+=A[u]*B[b]*A[v];MA++;}else{M+=B[u]*A[b]*B[v];MB++;}}
  const sum=a=>a.reduce((x,y)=>x+y,0),Ua=edge.map(row=>sum(B.map((v,i)=>v*(1-row[i])))),Ub=B.map((_,i)=>sum(A.map((p,a)=>p*edge[a][i])));let D=sum(A.map((p,a)=>p*Math.max(0,t-Ua[a])**2))+sum(B.map((p,b)=>p*Math.max(0,t-Ub[b])**2)),L=sum(A)+sum(B),score=3*D+8*M,target=t**3-Math.max(0,t-L)**3;
  if(star){stars++;if(score<target)throw Error("two sources");}if(MA&&MB)mixed++;
  for(let part of ["A","B"]){let own=part==="A"?A:B,opp=part==="A"?B:A;if(sum(opp)<t)continue;
   for(const [an,ad] of [[1,2],[3,5],[3,4]]){let p=0;for(const f of faces){let [ty,...s]=f.split(" ");if(ty!==part)continue;let [u,b,v]=s.map(Number);p+=opp[b]*own[v]*Math.max(0,an*t-ad*own[u]);}
    if(36*ad*ad*score+8*36*ad*p<t**3*(144*an*ad-64*an**2))throw Error("source marginal");charges++;}
   let src=new Set();for(const f of faces){let [ty,...v]=f.split(" ");if(ty===part)src.add(+v[0]);}for(let [C,K] of [[480,195],[480,240],[480,300],[480,360],[432,240],[220,220],[360,240],[240,200]]){
    // Both prices are rational with denominator 60.
    let X=Array.from(src).reduce((a,i)=>a+own[i]*Math.max(0,K*t-C*own[i]),0);
    let left=36*60*(180*D+C*M)+18*60*t*X,right=t**3*(18*60*K-K*K);
    if(left<right)throw Error("source-weight transfer");priceTests++;
    let low=Array.from(src).filter(i=>C*own[i]<K*t).length;
    if((C===432&&K===240&&low<=2||C===220&&K===220&&low<=1||C===480&&K===195&&low<=2)){if(180*D+C*M<60*t**3)throw Error("cardinality bound");countTests++;}
   }let blocked=new Set();for(const f of faces){let [ty,...s]=f.split(" ");if(ty===part&&5*own[+s[0]]<3*t)blocked.add(+s[0]);}let mass=Array.from(blocked).reduce((a,i)=>a+own[i],0);
   if(5*mass<=t){if(125*score<128*t**3)throw Error("source deletion");approvedDeletions++;}
  }
  if(sum(A)>=t&&sum(B)>=t)for(let [C,K]of [[480,240],[480,186],[444,240],[432,240],[480,300],[480,360]]){
   let src=new Set(),E=0;
   for(let f of faces){let [ty,aa,bb,cc]=f.split(" "),i=+aa,j=+bb,k=+cc,own=ty==="A"?A:B,opp=ty==="A"?B:A;if(C*own[i]<K*t){src.add(ty+i);E+=own[i]*opp[j]*own[k];}}
   let R=BigInt(t**3*(1080*K-K*K)+1080*(2*C-K)*E-2160*(180*D+C*M));
   if(R>0n&&8n*3600n*R*R>129600n**2n*BigInt(K)**2n*BigInt(src.size)*BigInt(E)*BigInt(t)**3n)throw Error("bilateral source moment");
   bilateralChecks++;
  }
  graphs++;
 }
 return {graphs,two_source_covers:stars,mixed_covers:mixed,alternating_squares:squares,source_marginal_inequalities:charges,four_fifths_deletion_checks:approvedDeletions,source_weight_bound_checks:priceTests,source_count_implications:countTests,bilateral_moment_tests:bilateralChecks,seed:712661};
}

console.log(JSON.stringify(testBilateralSources(), null, 2));
