function residualWord(m,emp){
 if(emp.length>m)return null;
 let counts=new Map([[0,m-emp.length]]),n=m,s=1,out=[];
 for(const a of emp)counts.set(a,(counts.get(a)||0)+1);
 while(n>0){
  const odd=[...counts].filter(([a,c])=>c%2);
  if(odd.length!==n%2)return null;
  if(n%2&&odd[0][0]>0)for(let i=(n-1)*s;i<n*s;i++)out.push([i,odd[0][0]]);
  counts=new Map([...counts].map(([a,c])=>[a,Math.floor(c/2)]));
  n=Math.floor(n/2);s*=2;
 }
 return out.sort((a,b)=>a[0]-b[0]);
}

function residualWordRegression(){
 let words=0,profiles=0,matched=0,unmatched=0;
 for(let m=0;m<=9;m++){
  const obs=new Map();
  for(let u=0;u<3**m;u++){
   let x=u,w=[],emp=[];for(let i=0;i<m;i++){let a=x%3;x=Math.floor(x/3);w.push(a);if(a)emp.push(a)}
   let key=emp.slice().sort((a,b)=>a-b).join(","),o=obs.get(key)||{n:0,fix:[]};o.n++;words++;
   let fixed=true;
   for(let s=1;2*s<=m&&fixed;s*=2)for(let i=0;i+2*s<=m;i+=2*s)if(w[i]!==w[i+s]){fixed=false;break}
   if(fixed){o.fix.push(w.join(","));unmatched++}else matched++;
   obs.set(key,o);
  }
  for(const [key,o] of obs){
   const emp=key?key.split(",").map(Number):[],v=residualWord(m,emp);
   if(o.fix.length!==o.n%2||Boolean(v)!==Boolean(o.fix.length))throw Error("residual parity");
   if(v){const w=Array(m).fill(0);for(const [i,a] of v)w[i]=a;if(w.join(",")!==o.fix[0])throw Error("residual position")}
   profiles++;
  }
 }
 return {words,profiles,matched,unmatched};
}

function patchResidualBase(source,wordSource){
 function patch(a,b){if(source.split(a).length!==2)throw Error("ambiguous residual patch "+a);source=source.replace(a,b)}
 patch("pairWins=0,intersectionCache=new Map();","pairWins=0,intersectionCache=new Map(),residualParents=0n,residualPairs=0n,residualGroups=0,residualEvals=0,residualPositive=0;");
 patch("rec.pairGroups=[];if(m<2)continue;","rec.pairGroups=[];rec.residual=rec.L;if(m<2)continue;");
 patch("if(2n*total>rec.L)throw Error('pair total')}","if(2n*total>rec.L)throw Error('pair total');rec.residual=rec.L-2n*total;}");
 const code=`
 const residualWord=(${wordSource});
 const empties=Array.from({length:g+1},()=>[]);
 for(let n=0;n<=g;n++)parts(n,emp=>{let ew=residualWord(m,emp);if(ew!==null)empties[n].push({emp,ew})});
 const lookup=new Map(inc[j].map((rec,i)=>[rec.par.join(','),i]));
 if(lookup.size!==inc[j].length)throw Error("duplicate parent type");
 const seen=inc[j].map(()=>0n),resBy=new Map(),occ=cs[j].a.slice();
 let pending=null,seenTotal=0n,pairedTotal=0n;
 function emitResidual(emp,ew){
   const key=occ.concat(emp).sort((a,b)=>a-b).join(','),idx=lookup.get(key);
   if(idx===undefined)return;
   seen[idx]++;seenTotal++;
   const w={idx,occ:occ.slice(),ew};
   if(pending===null){pending=w;return}
   const u=pending;pending=null;pairedTotal++;
   const inter=occ.map((a,h)=>Math.min(a,u.occ[h]));
   const oldEmpty=new Map(u.ew);
   for(const [h,a] of ew)if(oldEmpty.has(h))inter.push(Math.min(a,oldEmpty.get(h)));
   inter.sort((a,b)=>a-b);
   const i=Math.min(idx,u.idx),l=Math.max(idx,u.idx),k=i+"|"+l+"|"+inter.join(',');
   let z=resBy.get(k);
   if(z)z.pairs++;else resBy.set(k,{i,l,inter,pairs:1n});
 }
 function residualAlloc(i,left){
  if(i===occ.length){for(const {emp,ew} of empties[left])emitResidual(emp,ew);return}
  const a=cs[j].a[i];for(let h=0;h<=left;h++){occ[i]=a+h;residualAlloc(i+1,left-h)}
  occ[i]=a;
 }
 residualAlloc(0,g);
 for(let i=0;i<seen.length;i++)if(seen[i]!==inc[j][i].residual)throw Error("residual reverse incidence mismatch "+JSON.stringify({r,g,q,j,i,seen:String(seen[i]),expected:String(inc[j][i].residual)}));
 if(2n*pairedTotal+BigInt(pending!==null)!==seenTotal)throw Error("global residual mass");
 residualParents+=seenTotal;residualPairs+=pairedTotal;
 const resGroups=[];
 for(const v of resBy.values()){
  const rec1=inc[j][v.i],rec2=inc[j][v.l],cnt=intersectionCounts(v.inter);
  let common=S;for(const h of rec1.before)if(rec2.before.includes(h)&&cnt.get(h))common=ceil(common*powZ(h,cnt.get(h),true),S);
  const sameCount=Math.max(0,(cnt.get(j)||0)-1);
  if(common<S||sameCount){resGroups.push({rec1,rec2,common,sameCount,pairs:v.pairs});residualGroups++}
 }
 `;
 patch("function pairAdd(t0,t1){",code+"\n function pairAdd(t0,t1){");
 const loop=`
 const marginalCache=new Map(),v0=S-ceil(pp*t0,S);
 function marginal(rec){
  if(!marginalCache.has(rec))marginalCache.set(rec,[rec.lowerPref*power(v0,BigInt(rec.n-1),false)/S,rec.lowerPref*power(v,BigInt(rec.n-1),false)/S]);
  return marginalCache.get(rec)
 }
 for(const g of resGroups){
  const [r0,r1]=marginal(g.rec1),[s0,s1]=marginal(g.rec2);
  const c0=ceil(g.common*power(S-same,BigInt(g.sameCount),true),S),c1=ceil(g.common*power(S-pp*t1/S,BigInt(g.sameCount),true),S);
  function end(r,s,c){return c>0n&&r<S&&s<S?g.pairs*S*r*s*(S-c)/(c*(S-r)*(S-s)):0n}
  let a=end(r1,s1,c0),l=end(r0,s0,c0),h=end(r1,s1,c1),b=l<h?l:h;
  if(b>a)a=b;
  secondGain+=a*a*(g.pairs-1n)/(2n*g.pairs*S)+add*a/S;add+=a;
  residualEvals++;if(a)residualPositive++;
 }
 return add+secondGain}`;
 patch("return add+secondGain}",loop);
 patch("positivePairEvals,pairWins});","positivePairEvals,pairWins,residualParents:String(residualParents),residualPairs:String(residualPairs),residualGroups,residualEvals,residualPositive});");
 return source;
}

function residualReplay(endpoint,dyadicDensity,second,exact,full,adapt,overlap,base,mixed,prior,prev,local,baseline,dyadic){
 const needle="function mixedThirdReplay(source,prior,prev,local,baseline){";
 if(mixed.split(needle).length!==2)throw Error("ambiguous mixed entry");
 mixed=mixed.replace(needle,needle+"\nsource=("+patchResidualBase.toString()+")(source,"+JSON.stringify(residualWord.toString())+");");
 return new Function(endpoint+"\nreturn endpointReplay")()(dyadicDensity,second,exact,full,adapt,overlap,base,mixed,prior,prev,local,baseline,dyadic);
}
