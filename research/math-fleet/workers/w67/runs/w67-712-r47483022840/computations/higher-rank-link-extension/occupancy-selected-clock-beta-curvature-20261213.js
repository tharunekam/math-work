function betaCurvatureReplay(prior,prev,local,baseline){
const S=10n**30n,P=10n**12n,ceil=(a,b)=>(a+b-1n)/b;
const fac=[1n];for(let i=1;i<=60;i++)fac.push(fac[i-1]*BigInt(i));
const choose=(a,b)=>fac[a]/fac[a-b]/fac[b];
function parts(k,fn){function rec(n,a,v){if(!n){fn(v);return}for(let b=a;b<=n;b++)rec(n-b,b,[...v,b])}rec(k,1,[])}
function groups(a){let out=[];for(let b of a){let x=out.at(-1);if(x&&x[0]===b)x[1]++;else out.push([b,1])}return out}
const sym=a=>groups(a).reduce((d,[b,n])=>d*fac[n],1n),words=(a,k)=>fac[k]/a.reduce((v,b)=>v*fac[b],1n);
function power(a,e,up){let v=S;while(e){if(e&1n)v=up?ceil(v*a,S):v*a/S;e>>=1n;if(e)a=up?ceil(a*a,S):a*a/S}return v}
let results=[];
for(const old of baseline.results){
 const row=prior.results.find(x=>x.r===old.r&&x.g===old.g),previous=prev.results.find(x=>x.r===old.r&&x.g===old.g),loc=local.results.find(x=>x.r===old.r&&x.g===old.g);
 let {r,g,q}=old,k=r+g,F=fac[k]/fac[r],dr=BigInt(q)**BigInt(r),den=F*dr*S,cs=[],map=new Map(),p=row.p.map(BigInt),z=p.map(v=>S*(P-v)/P),ff=[1n];
 if(den!==BigInt(old.upperDenominator)||row.q+old.off!==q)throw Error("pinned denominator");
 for(let i=0;i<k;i++)ff.push(ff[i]*BigInt(q-i));
 parts(r,a=>{let o=ff[a.length]/sym(a),w=words(a,r);map.set(a.join(","),cs.length);cs.push({a,o,w,m:o*w})});
 if(cs.reduce((a,b)=>a+b.m,0n)!==dr)throw Error("mass");
 let rr=cs.map(()=>0);previous.selectedOrder.forEach((j,i)=>rr[j]=i);
 let changes=new Map(loc.changes.map(x=>[x.parent.join(","),x.order])),surv=cs.map(()=>S),inc=cs.map(()=>[]),low=z.map(()=>new Map()),high=z.map(()=>new Map());
 function powZ(j,n,up){let m=(up?high:low)[j];if(!m.has(n))m.set(n,power(z[j],BigInt(n),up));return m.get(n)}
 parts(k,a=>{
   let o=ff[a.length]/sym(a),gg=groups(a),nn=new Map(),child=[];
   function group(i,left,weight){if(i===gg.length){if(!left){let j=map.get([...child].sort((a,b)=>a-b).join(","));if(j===undefined)throw Error("child");nn.set(j,(nn.get(j)||0n)+weight)}return}
   let [b,num]=gg[i];function alloc(x,remain,rest,mul){if(!x){let len=child.length;for(let z=0;z<remain;z++)child.push(b);group(i+1,rest,mul);child.length=len;return}for(let z=0;z<=Math.min(remain,Math.floor(rest/x));z++){let len=child.length;if(b>x)for(let u=0;u<z;u++)child.push(b-x);alloc(x-1,remain-z,rest-z*x,mul*choose(remain,z));child.length=len}}
   alloc(Math.min(b,left),num,left,weight)}group(0,g,1n);
   let terms=[...nn].map(([j,n])=>{if(o*n%cs[j].o)throw Error("incidence");return {j,n:Number(n),L:o*n/cs[j].o}}),order=changes.get(a.join(","));terms=order?order.map(j=>terms.find(t=>t.j===j)):terms.sort((a,b)=>rr[a.j]-rr[b.j]);let pref=S;
   for(let {j,n,L} of terms){if(p[j]&&pref){inc[j].push({n,L,pref});if(surv[j]){let tie=ceil((S-powZ(j,n,false))*P,BigInt(n)*p[j]);if(tie>S)tie=S;let request=ceil(pref*tie,S);if(request>S)request=S;surv[j]=surv[j]*power(S-request,L,false)/S}}pref=ceil(pref*powZ(j,n,true),S)}
 });
 let grid=[];for(let j=0;j<=20;j++)grid.push(S-S/(2n**BigInt(j)));grid.push(S);grid=grid.flatMap((v,i)=>i+1<grid.length?[v,(v+grid[i+1])/2n]:[v]);
 let fiveWins=0,fiveEvals=0,correctedWins=0,curvatureEvals=0,positiveCurvatures=0,changedTypes=0,delta=0n,oldSaving=0n,newSaving=0n;
 for(let j=0;j<cs.length;j++){
   if(!p[j])continue;
   function survival(t){let u=S-(S-z[j])*t/S,product=S,cache=new Map();for(let {n,L,pref} of inc[j]){if(!cache.has(n))cache.set(n,power(u,BigInt(n-1),true));let req=ceil(pref*cache.get(n),S);if(req>S)req=S;product=product*power(S-req,L,false)/S;if(!product)break}return product}
   if(survival(S)<=surv[j])continue;
   function intervalSurvival(t0,t1){
     let dt=t1-t0,pp=S-z[j],a=S-pp*t0/S,b=S-ceil(pp*t1,S),al=S-ceil(pp*t0,S),bu=S-pp*t1/S,prod=S,paired=S,half0=S,half1=S,nodes=[S,S,S,S],three=[S,S,S,S,S,S],four=[S,S,S,S,S,S,S,S],means=new Map(),lowerMeans=new Map();
     const center=(t0+t1)/2n,cuts=[t0,(t0+center)/2n,center,(center+t1)/2n,t1],qnodes=Array(16).fill(S),five=Array(20).fill(S);
     // The pair (midProd, midCorrection) accumulates constant and first-order product terms.
     let midProd=Array(4).fill(S),midCorrection=Array(4).fill(0n),second=Array(4).fill(0n),bp=Array(8).fill(S),bc=Array(8).fill(0n),complete=true;
     for(let {n,L,pref} of inc[j]){
       if(!means.has(n)){let mean=n===1?S:ceil((power(a,BigInt(n),true)-power(b,BigInt(n),false))*S*S,BigInt(n)*pp*dt);let left=power(a,BigInt(n-1),true);if(mean>left)mean=left;if(mean>S)mean=S;if(mean<0n)throw Error("negative upper mean");means.set(n,mean)}
       let req=ceil(pref*means.get(n),S);if(req>S)req=S;let m=S-req;prod=prod*power(m,L,false)/S;
       let pair=m*m/S;
       if(L>=2n){let n2=2*n-1;if(!lowerMeans.has(n2)){let num=power(al,BigInt(n2),false)-power(bu,BigInt(n2),true);let lm=n2===1?S:(num<=0n?0n:num*S*S/(BigInt(n2)*pp*dt));if(lm>S)lm=S;lowerMeans.set(n2,lm)}let direct=S-2n*req+pref*pref*lowerMeans.get(n2)/(S*S);if(direct>pair)pair=direct;if(pair>S)throw Error("pair above one")}
       let bestGroup=power(pair,L/2n,false);if(L%2n)bestGroup=bestGroup*m/S;
       if(L>=3n){function moment(e,up){if(e===0)return S;let n=e+1,num=up?power(a,BigInt(n),true)-power(b,BigInt(n),false):power(al,BigInt(n),false)-power(bu,BigInt(n),true);if(num<=0n)return 0n;let val=up?ceil(num*S*S,BigInt(n)*pp*dt):num*S*S/(BigInt(n)*pp*dt);return val>S?S:val}
         let e=n-1,p2=pref*pref*moment(2*e,false)/(S*S),p3=ceil(pref**3n*moment(3*e,true),S**3n),triple=S-3n*req+3n*p2-p3,fallback=pair*m/S;if(triple<fallback)triple=fallback;if(triple>S)throw Error("triple >1");
         let v=power(triple,L/3n,false),rem=L%3n;if(rem===1n)v=v*m/S;if(rem===2n)v=v*pair/S;if(v>bestGroup)bestGroup=v;
         if(L>=4n){let p4=pref**4n*moment(4*e,false)/(S**4n),quad=S-4n*req+6n*p2-4n*p3+p4,fb=pair*pair/S;if(quad<fb)quad=fb;if(quad>S)throw Error("quad >1");let w=power(quad,L/4n,false),rr=L%4n;if(rr===1n)w=w*m/S;if(rr===2n)w=w*pair/S;if(rr===3n)w=w*triple/S;if(w>bestGroup)bestGroup=w}}
       if(L>=2n){let f0=S-ceil(pref*power(a,BigInt(n-1),true),S),f1=S-ceil(pref*power(bu,BigInt(n-1),true),S);if(f0<0n||f1<f0||f1>S)throw Error("bad chord");if(f1>f0){let num=power(f1,L+1n,false)-power(f0,L+1n,true),chord=num>0n?num*S/((L+1n)*(f1-f0)):0n;if(chord>S)throw Error("chord >1");if(chord>bestGroup)bestGroup=chord}}
       let mid=(t0+t1)/2n,x=S-ceil(pref*power(a,BigInt(n-1),true),S),y=S-ceil(pref*power(S-pp*mid/S,BigInt(n-1),true),S),z1=S-ceil(pref*power(bu,BigInt(n-1),true),S);
       function chordLo(x,y,L){if(y===x)return power(x,L,false);if(y<x)throw Error("split endpoints");let num=power(y,L+1n,false)-power(x,L+1n,true);return num>0n?num*S/((L+1n)*(y-x)):0n}
       let h0=chordLo(x,y,L),h1=chordLo(y,z1,L),weighted=((mid-t0)*h0+(t1-mid)*h1)/dt;if(weighted>bestGroup)bestGroup=weighted;half0=half0*h0/S;half1=half1*h1/S;
       for(let [i,l,h] of [[0,x,y],[2,y,z1]]){nodes[i]=nodes[i]*power((11n*l+3n*h)/14n,L,false)/S;nodes[i+1]=nodes[i+1]*power((3n*l+11n*h)/14n,L,false)/S}
       for(let [i,l,h] of [[0,x,y],[3,y,z1]])for(let [j,num] of [[0,7n],[1,31n],[2,55n]])three[i+j]=three[i+j]*power(((62n-num)*l+num*h)/62n,L,false)/S;
       for(let [i,l,h] of [[0,x,y],[4,y,z1]])for(let [j,num] of [[0,15n],[1,61n],[2,105n],[3,151n]])four[i+j]=four[i+j]*power(((166n-num)*l+num*h)/166n,L,false)/S;
       let vals=cuts.map(t=>S-ceil(pref*power(S-pp*t/S,BigInt(n-1),true),S));
       for(let c=0;c<4;c++)if(cuts[c+1]>cuts[c]){
         for(let [h,num] of [[0,15n],[1,61n],[2,105n],[3,151n]]){let v=((166n-num)*vals[c]+num*vals[c+1])/166n;qnodes[4*c+h]=qnodes[4*c+h]*power(v,L,false)/S}
         for(let [h,num] of [[0,1n],[1,4n],[2,6n],[3,8n],[4,11n]]){let v=((12n-num)*vals[c]+num*vals[c+1])/12n;five[5*c+h]=five[5*c+h]*power(v,L,false)/S;fiveEvals++}
         let e=n-1,midval=(vals[c]+vals[c+1])/2n,curve=0n;
         if(e>=2){let pd=pp*(cuts[c+1]-cuts[c])/S,right=S-ceil(pp*cuts[c+1],S);curve=pref*(BigInt(e)*BigInt(e-1)/2n)*pd*pd*power(right,BigInt(e-2),false)/(S*S*S)}
         let base=power(midval,L,false),cor=curve&&L?L*curve*power(midval,L-1n,false)/S:0n;
         let cor2=L>=2n&&curve?L*(L-1n)/2n*curve*curve*power(midval,L-2n,false)/(S*S):0n;
         second[c]=(second[c]*base+midCorrection[c]*cor+midProd[c]*cor2)/S;
         for(let h=0;h<2;h++){let i=2*c+h,v=((h?5n:13n)*vals[c]+(h?13n:5n)*vals[c+1])/18n,bb=power(v,L,false),cc=curve&&L?L*curve*power(v,L-1n,false)/S:0n;bc[i]=(bc[i]*bb+bp[i]*cc)/S;bp[i]=bp[i]*bb/S;}
         midCorrection[c]=(midCorrection[c]*base+midProd[c]*cor)/S;midProd[c]=midProd[c]*base/S;
         curvatureEvals++;if(curve)positiveCurvatures++;
       }
       paired=paired*bestGroup/S;
       // Preserve the old replay's early exit. A partially accumulated correction is never used.
       if(!prod&&!paired&&!half0&&!half1&&nodes.every(x=>!x)&&three.every(x=>!x)&&four.every(x=>!x)&&qnodes.every((v,i)=>cuts[Math.floor(i/4)]===cuts[Math.floor(i/4)+1]||!v)&&five.every((v,i)=>cuts[Math.floor(i/5)]===cuts[Math.floor(i/5)+1]||!v)){complete=false;break}
     }
     let midpoint=(t0+t1)/2n,quad=((midpoint-t0)*(nodes[0]+nodes[1])+(t1-midpoint)*(nodes[2]+nodes[3]))/(2n*dt),joint=((midpoint-t0)*half0+(t1-midpoint)*half1)/dt;
     if(joint>paired)paired=joint;if(quad>paired)paired=quad;
     let w3=i=>961n*(three[i]+three[i+2])+1534n*three[i+1],quad3=((midpoint-t0)*w3(0)+(t1-midpoint)*w3(3))/(3456n*dt);if(quad3>paired)paired=quad3;
     let w4=i=>5437n*(four[i]+four[i+3])+6983n*(four[i+1]+four[i+2]),quad4=((midpoint-t0)*w4(0)+(t1-midpoint)*w4(4))/(24840n*dt);if(quad4>paired)paired=quad4;
     let qsum=0n;for(let c=0;c<4;c++){let i=4*c;qsum+=(cuts[c+1]-cuts[c])*(5437n*(qnodes[i]+qnodes[i+3])+6983n*(qnodes[i+1]+qnodes[i+2]))}let quarter=qsum/(24840n*dt);if(quarter>paired)paired=quarter;
     let fsum=0n,csum=0n,bsum=0n,ssum=0n;for(let c=0;c<4;c++){let i=5*c,dtc=cuts[c+1]-cuts[c];fsum+=dtc*(352n*(five[i]+five[i+4])+425n*(five[i+1]+five[i+3])+196n*five[i+2]);csum+=dtc*midCorrection[c];let bval=bc[2*c]+bc[2*c+1],mval=2n*midCorrection[c];bsum+=dtc*(bval>mval?bval:mval);ssum+=dtc*second[c]}let fiveavg=fsum/(1750n*dt);if(fiveavg>paired){paired=fiveavg;fiveWins++}
     let corrected=complete?(6n*fsum+1750n*csum)/(10500n*dt):0n;if(corrected>S)throw Error("curvature bound above one");if(corrected>paired)correctedWins++;
     let enhanced=complete?(60n*fsum+8750n*bsum+3500n*ssum)/(105000n*dt):0n;if(enhanced>S||enhanced<corrected)throw Error('enhanced bound');
     return [prod,paired,enhanced>paired?enhanced:paired];
   }
   let oldIntegral=0n,newIntegral=0n;
   for(let i=0;i+1<grid.length;i++){let dt=grid[i+1]-grid[i],left=survival(grid[i]),[avg,old,newer]=intervalSurvival(grid[i],grid[i+1]),base=avg>left?avg:left;oldIntegral+=dt*(old>base?old:base)/S;newIntegral+=dt*(newer>base?newer:base)/S}
   let oldS=oldIntegral>surv[j]?oldIntegral:surv[j],newS=newIntegral>surv[j]?newIntegral:surv[j];
   if(newS<oldS||newS>S)throw Error("survival bounds");
   let oldCost=F*cs[j].m*((S-z[j])*oldS/S),newCost=F*cs[j].m*((S-z[j])*newS/S);
   oldSaving+=oldCost;newSaving+=newCost;if(newCost>oldCost){changedTypes++;delta+=newCost-oldCost}
 }
 if(fiveWins!==old.fiveWins||fiveEvals!==old.fiveEvals)throw Error("old five-node replay counts "+JSON.stringify({r,g,fiveWins,fiveEvals,expected:[old.fiveWins,old.fiveEvals]}));
 if(newSaving-oldSaving!==delta)throw Error("saving difference");
 let oldUpper=BigInt(old.upperNumerator),newUpper=oldUpper-delta,oldLower=(den-oldUpper)*S/den,newLower=(den-newUpper)*S/den;
 if(oldLower!==BigInt(old.lower30)||newUpper<0n||newLower<oldLower)throw Error("pinned floor");
 results.push({r,g,q,off:old.off,oldUpper:String(oldUpper),upperNumerator:String(newUpper),upperDenominator:String(den),prior_lower30:String(oldLower),lower30:String(newLower),gain30:String(newLower-oldLower),oldSelectedSaving:String(oldSaving),newSelectedSaving:String(newSaving),savingGain:String(delta),fiveWins,fiveEvals,correctedWins,curvatureEvals,positiveCurvatures,changedTypes});
}
return results;
}

// Invoke betaCurvatureReplay(prior,prev,local,baseline) on the four pinned inputs in the receipt.
// Parse the last JSON fenced block of the two Markdown inputs.
