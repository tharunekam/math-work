function primary(){
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a},frac=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);let g=gcd(n,d);return [n/g,d/g]},add=(a,b)=>frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>frac(a[0]*b[0],a[1]*b[1]),div=(a,b)=>frac(a[0]*b[1],a[1]*b[0]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],lt=(a,b)=>le(a,b)&&!le(b,a),str=a=>a.join("/"),sum=a=>a.reduce(add,frac(0)),prod=a=>a.reduce(mul,frac(1)),one=frac(1),sub=(a,b)=>add(a,[-b[0],b[1]]);
 const ng=(a,b)=>Number(gcd(BigInt(a),BigInt(b))),lcm=(a,b)=>a/ng(a,b)*b;
 const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;};
 function inv(a,m){let b=m,x=1n,y=0n;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y];}if(a!==1n)throw Error("inverse");return (x%m+m)%m}
 function wheel(def){
  let rows=[],period=12,M=2n,R=1n;
  for(const [p,P,kind,S,chosen] of def){
   if(!prime(p))throw Error("prime "+p);
   let vals=[],a=0,b=1;do{vals.push(a);[a,b]=[b,(a+b)%p];if(vals.length>P)throw Error("period "+p)}while(a!==0||b!==1);if(vals.length!==P)throw Error("exact period");
   let Q=P/ng(P,6),L=lcm(12,Q);period=lcm(period,L);
   let supp=[];let ex=Q/ng(Q,12);for(let ell=2;ell<=ex;ell++)if(prime(ell)&&ex%ell===0)supp.push(ell);if(supp.join()!==S.join()||S.reduce((a,b)=>a*b,1)!==ex)throw Error("support");
   let cells=[];for(let u=1;u<L;u+=12)if(ng(u,L)===1)cells.push([u,vals[(6*u)%P]]);
   let hit=cells.find(([u])=>S.every((ell,i)=>u%ell===chosen[i]));if(!hit||hit[1]===0)throw Error("chosen zero "+p);
   let r=hit[1];let hits=cells.filter(([u,x])=>x===r);if(hits.length!==1||!hits.every(([u])=>S.every((ell,i)=>u%ell===chosen[i])))throw Error("not single tuple "+p);
   let q=BigInt(p);R+=M*(((BigInt(r)-R)%q+q)%q*inv(M%q,q)%q);M*=q;
   rows.push({p,P,Q,kind,S,chosen,R:r,cells:cells.length});
  }
  let total=0,avoid=0,bad=0,hitCounts={};
  for(let u=1;u<period;u+=12){if(ng(u,period)!==1)continue;total++;const hits=rows.filter(r=>r.S.every((ell,i)=>u%ell===r.chosen[i]));if(hits.some(r=>r.kind==="hard"))continue;avoid++;let n=hits.filter(r=>r.kind==="soft").length;hitCounts[n]=(hitCounts[n]||0)+1;if(n>=2)bad++}
  return {rows,period,M:String(M),R:String(R),total,avoid,bad,hitCounts};
 }
 const hard=wheel([[5,20,"hard",[5],[2]],[11,10,"hard",[5],[3]],[31,30,"hard",[5],[4]],[71,70,"hard",[5,7],[1,1]],[911,70,"hard",[5,7],[1,2]],[141961,140,"hard",[5,7],[1,3]],[331,110,"hard",[5,11],[1,1]],[661,220,"hard",[5,11],[1,2]],[39161,110,"hard",[5,11],[1,3]],[474541,220,"hard",[5,11],[1,4]],[131,130,"hard",[5,13],[1,1]]]);
 const lambdas={5:frac(1,240),7:frac(1,2),11:frac(3,5),13:frac(11,12)};
 // Each hub deletion removes the whole family; each leaf deletion can discard the hub restriction.
 const loads={};for(let v of [5,7,11,13]){let terms=hard.rows.filter(r=>r.S.includes(v)).map(r=>v===5?frac(1,r.S.reduce((s,p)=>s*(p-1),1)):frac(1,v-1));loads[v]=sum(terms);if(!le(loads[v],sub(one,lambdas[v])))throw Error("projected hard load");}
 const lower=prod(Object.values(lambdas));if(!le(lower,frac(hard.avoid,hard.total)))throw Error("avoid lower");
 // In original separate-atom deletion every term is >= unconditional probability.
 // Leaf lambda <= 1-k/(4s). Both choices of hub deletion have the following lower bound.
 const oldHub=add(frac(3,4),sum([[3,6],[4,10],[1,12]].map(([k,s])=>{const up=sub(one,frac(k,4*s));let full=div(frac(1,4*s),up);if(!le(full,frac(1,4)))throw Error("min");return mul(frac(k),full)})));
 if(!lt(one,oldHub)||!lt(frac(4,27),frac(1,4)))throw Error("old impossibility");
 if(hard.total!==2880||hard.avoid!==198)throw Error("hard counts");
 const soft=wheel([[5,20,"hard",[5],[2]],[11,10,"hard",[5],[3]],[31,30,"hard",[5],[4]],[71,70,"hard",[5,7],[2,1]],[61,60,"soft",[5],[1]],[13,28,"soft",[7],[1]],[3,8,"core",[],[]]]);
 const bx=frac(1,4),by=frac(1,6),B=mul(bx,by),lx=frac(1,8),ly=frac(1,2);const loadx=add(frac(3,4),div(B,ly)),loady=by;if(!le(loadx,sub(one,lx))||!le(loady,sub(one,ly)))throw Error("soft hard budget");
 const ux=sub(one,add(frac(3,4),B)),uy=sub(one,B);
 const oldCut=div(B,ux),oldFiber=[one,div(bx,ux),div(by,uy),div(B,mul(ux,uy))].map(a=>le(a,one)?a:one).sort((a,b)=>lt(a,b)?-1:lt(b,a)?1:0)[0];
 if(!lt(by,oldCut)||!lt(by,oldFiber)||soft.total!==24||soft.avoid!==6||soft.bad!==1)throw Error("soft strict");
 // Nonredundant abstract family: 15 ten-valued leaves, a binary hub.
 let leafprod=prod(Array(15).fill(frac(19,20))),pabs=frac(1,20),xmax=frac(1,4),cap=lt(leafprod,xmax)?xmax:leafprod;
 let absCut=div(pabs,cap),absFiber=frac(2,19),absMoment=frac(1,10),avoid=add(frac(1,2),mul(frac(1,2),prod(Array(15).fill(frac(9,10))))),actual=div(pabs,avoid);
 if(!lt(absMoment,absCut)||!lt(absMoment,absFiber)||!lt(actual,absMoment)||!le(mul(frac(15),div(pabs,frac(9,10))),frac(5,6)))throw Error("abstract strict");
 return {hard,hardBudgets:Object.fromEntries(Object.entries(lambdas).map(([k,v])=>[k,str(v)])),hardLoads:Object.fromEntries(Object.entries(loads).map(([k,v])=>[k,str(v)])),hardLower:str(lower),oldHubLower:str(oldHub),lopsidedCliqueMaximum:"4/27",soft,softBudgets:{5:str(lx),7:str(ly)},softProjected:str(by),softOldCutLower:str(oldCut),softOldFiberLower:str(oldFiber),abstract:{projected:str(absMoment),oldCutLower:str(absCut),oldFiberLower:str(absFiber),actual:str(actual)},status:"PASS"};
}
function audit(out){
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},ng=(a,b)=>Number(gcd(BigInt(a),BigInt(b)));
 function pair(n,p){if(n===0)return [0n,1n];let [a,b]=pair(n>>1,p),c=a*((2n*b-a+p)%p)%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d];}
 let sieve=Array(691).fill(true);sieve[0]=sieve[1]=false;for(let p=2;p*p<sieve.length;p++)if(sieve[p])for(let j=p*p;j<sieve.length;j+=p)sieve[j]=false;const small=sieve.flatMap((x,i)=>x?[i]:[]);
 let totalChecks=0,localChecks=0;
 function verify(w){
  let period=12,M=2n;
  for(const r of w.rows){const p=BigInt(r.p);if(r.p<2||Math.sqrt(r.p)>=sieve.length||small.some(q=>q*q<=r.p&&r.p%q===0))throw Error("independent primality");if(pair(r.P,p).join()!=="0,1")throw Error("return");for(let d=1;d<r.P;d++)if(r.P%d===0&&pair(d,p).join()==="0,1")throw Error("smaller period");
   const Q=r.P/ng(r.P,6),L=12*Q/ng(12,Q);period=period*L/ng(period,L);M*=p;
   if(BigInt(w.R)%p!==BigInt(r.R)||r.R===0)throw Error("CRT");
   let n=0;for(let u=1;u<L;u+=12)if(ng(u,L)===1){n++;localChecks++;if((pair(6*u,p)[0]===BigInt(r.R))!==r.S.every((ell,i)=>u%ell===r.chosen[i]))throw Error("local predicate");}if(n!==r.cells)throw Error("cells");
  }
  if(period!==w.period||M!==BigInt(w.M)||BigInt(w.R)<0n||BigInt(w.R)>=M||BigInt(w.R)%2n!==1n)throw Error("global CRT");
  let total=0,avoid=0,bad=0,hitCounts={},witness=null;
  for(let u=1;u<period;u+=12){if(ng(u,period)!==1)continue;total++;let h=0,s=0;for(let r of w.rows){let z=pair(6*u,BigInt(r.p))[0]===BigInt(r.R);totalChecks++;if(z!==r.S.every((ell,i)=>u%ell===r.chosen[i]))throw Error("global predicate");if(z&&r.kind==="hard")h++;if(z&&r.kind==="soft")s++;}if(h)continue;avoid++;if(witness===null&&s<2)witness=u;hitCounts[s]=(hitCounts[s]||0)+1;if(s>=2)bad++;}
  if(total!==w.total||avoid!==w.avoid||bad!==w.bad||JSON.stringify(hitCounts)!==JSON.stringify(w.hitCounts))throw Error("enumeration");
  return {total,avoid,bad,witness,hitCounts};
 }
 const hard=verify(out.hard),soft=verify(out.soft);
 // Independent regression: all triples of distinct binary atoms on three variables.
 // Check all projected deletion budgets with uniform lambda=1/2 using integer arithmetic.
 const V=7,atoms=[];for(let S=1;S<=7;S++)for(let a=0;a<=7;a++)if((a&~S)===0)atoms.push({S,a});
 const pop=x=>{let r=0;while(x){r+=x&1;x>>=1;}return r};
 let families=0,passing=0,inequalities=0,conditional=0,strict=0;
 for(let i=0;i<atoms.length;i++)for(let j=i+1;j<atoms.length;j++)for(let k=j+1;k<atoms.length;k++){
  const A=[atoms[i],atoms[j],atoms[k]];families++;let good=true;
  function proj(B,D){let K=B.S&~D;for(const a of A)if((a.S&D)===0)K&=~((a.a^B.a)&a.S);return B.S&D|K;}
  // Scaled by 8: numerator = 2^(-|projection|), denominator = 2^(-|D minus v|).
  for(let v=1;v<=4;v<<=1){let load=0;for(let B of A)if(B.S&v){let best=Infinity;for(let D=1;D<=7;D++)if(D&v)best=Math.min(best,2**(3-pop(proj(B,D))+pop(D&~v)));load+=best;}if(load>4)good=false;}
  if(!good)continue;passing++;
  const P=Array(8).fill(0);for(let U=0;U<=7;U++)for(let x=0;x<8;x++)if(!A.some(a=>(a.S&~U)===0&&(x&a.S)===a.a))P[U]++;
  for(let U=1;U<=7;U++)for(let v=1;v<=4;v<<=1)if(U&v){inequalities++;if(2*P[U]<P[U&~v])throw Error("deletion regression");}
  if(P[7]===0)throw Error("zero");
  for(let B of atoms){let count=0;for(let x=0;x<8;x++)if((x&B.S)===B.a&&!A.some(a=>(x&a.S)===a.a))count++;let best=Infinity,old=Infinity;
   for(let D=0;D<=7;D++){let pd=pop(D),p=pop(proj(B,D));let n=2**(3-p+pd);best=Math.min(best,n);if(count*8>n*P[7])throw Error("conditional regression");conditional++;
    let fiber=2**(3-pop(B.S&D)+pd);old=Math.min(old,fiber);let conflict=A.some(a=>(a.S&D)===0&&((a.a^B.a)&a.S&B.S)!==0);if(!conflict)old=Math.min(old,2**(3-pop(B.S)+pd));
   }if(best<old)strict++;
  }
 }
 return {status:"PASS",hard,soft,totalChecks,localChecks,abstractRegression:{families,passing,inequalities,conditional,strict}};
}
const out=primary();console.log(JSON.stringify({out,verification:audit(out)}));
