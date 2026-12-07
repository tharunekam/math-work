import {readFileSync} from 'node:fs';
const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), 'utf8'));

function jinPoly(J){const ids=[...Array(11).keys()],wt=J.wt,C=J.ten_times_inverse,adm=[];for(let m=0;m<2048;m++){if(!J.edges.every(([i,j])=>!((m>>i&1)&&(m>>j&1))))continue;let d=10-ids.reduce((s,i)=>s+(m>>i&1)*wt[i],0);if(d)adm.push([m,d])}
const V=[{kind:'origin',den:1,z:wt.map(()=>0)}];for(let j of ids)V.push({kind:'mark',j,den:10*wt[j],z:ids.map(i=>29*C[i][j]-wt[i]*wt[j])});for(let [m,d] of adm)V.push({kind:'row',m,d,den:10*d,z:ids.map(i=>-29*ids.reduce((s,j)=>s+((m>>j)&1)*C[i][j],0)-wt[i]*d)});
const policies=J.two_unit_endpoint_enumeration[29].attainers.map(([m,p,r])=>({m,p,fam:r,r,base:ids.map(i=>i===p?r/2:((m>>i)&1)*wt[i])}));
return {V,policies};}


function exactHull(J,V,num,den,allowed){const ids=Array.from({length:11},(_,i)=>i),H=[417,834,676,360,720],N=BigInt,abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a),need=(v,s)=>{if(!v)throw Error(s)};
function normalize(den,v,b,p){const vals=[...v,...b.map(z=>z[1])],g=vals.reduce(gcd,den);den/=g;const f=den%2n?2n:1n;return {D:den*f,v:v.map(z=>z/g*f),b:b.map(([m,z])=>[m,z/g*f]).filter(k=>k[1]>0n),p}}
function comb(P,coef,p){let D=P.reduce((s,x,i)=>s+coef[i]*x.D,0n),v=ids.map(k=>P.reduce((s,x,i)=>s+coef[i]*x.v[k],0n)),B={};P.forEach((x,i)=>x.b.forEach(([m,z])=>B[m]=(B[m]||0n)+coef[i]*z));return normalize(D,v,Object.entries(B).map(([m,z])=>[Number(m),z]),p)}
const old=V.map((x,j)=>({x,j})).filter(({x})=>!H.includes(x.m)||allowed.includes(x.m)).map(({x,j})=>{let D=N(2*den*x.den),v=ids.map(i=>D*N(J.wt[i])+N(2*num*x.z[i])),b=x.kind==='row'?[[x.m,N(2*num*29*x.den/x.d)]]:[];return normalize(D,v,b,[j])}),neg=old.filter(s=>s.v.some(z=>z<0n)),F=old.filter(s=>s.v.every(z=>z>=0n));let combos=0;
function det(A){if(!A.length)return 1n;if(A.length===1)return A[0][0];return A[0].reduce((s,x,i)=>s+(i%2?-1n:1n)*x*det(A.slice(1).map(row=>row.filter((_,j)=>j!==i))),0n)}
const axes=neg.map(s=>{const a=ids.filter(i=>s.v[i]<0n);need(a.length===1,'one negative coordinate');return a[0]});
for(let h=1;h<2**neg.length;h++){const sel=neg.filter((_,i)=>h>>i&1),ax=axes.filter((_,i)=>h>>i&1);if(new Set(ax).size<ax.length)continue;for(let b of old){if(sel.includes(b))continue;let P=[...sel,b],M=ax.map(i=>P.map(s=>s.v[i])),c=P.map((_,i)=>(i%2?-1n:1n)*det(M.map(row=>row.filter((_,j)=>j!==i))));if(c.every(q=>q<0n))c=c.map(z=>-z);if(c.some(q=>q<=0n))continue;let s=comb(P,c,P.map(t=>t.p[0]));if(s.v.some(z=>z<0n))continue;F.push(s);combos++}}
function guarded(F,R,prior=0) {
 const w=F.map(s=>N(den)*R.reduce((sum,m)=>sum+s.v.reduce((a,z,i)=>a+((J.R[i]&m)===0?z:0n),0n)+s.b.reduce((a,[r,z])=>a+((r&m)===0?z:0n),0n),0n)-N(R.length*(10*den-num))*s.D);
 const out=[],pos=[],neg=[],index=1<<prior;
 for(let i=0;i<F.length;i++){if(w[i]>=0n)out.push({...F[i],locks:(F[i].locks||0)|(w[i]===0n?index:0)});if(w[i]>0n)pos.push(i);if(w[i]<0n)neg.push(i)}
 let possible=0;const bitcount=n=>{let r=0;while(n){r++;n&=n-1}return r},zero=F.map(s=>s.v.reduce((m,q,i)=>q===0n?m|(1<<i):m,0));
 for(let a of pos)for(let b of neg){
   const u=F[a],v=F[b],common=(u.locks||0)&(v.locks||0),num=bitcount(zero[a]&zero[b])+bitcount(common);
   const p=[...new Set(u.p.concat(v.p))];if(p.length>num+2)continue;
   const q=comb([u,v],[-w[b],w[a]],p);q.locks=common|index;out.push(q);possible++;
 }
 return {out,positive:pos.length,negative:neg.length,cut_edges:possible};
}
return {F,neg:neg.map(s=>s.p),original:old.length,combos,guarded};}


function integerRows(J,F,recipes,Cnum,Cden){
 const masklist=[...new Set(F.flatMap(q=>q.b.map(z=>z[0])).concat(J.R))];
 const need=(test,message)=>{if(!test)throw Error(message)};
 const pol=recipes.map(r=>r.slice(0,3)),weights=recipes.map(r=>r[4]),nf=weights.reduce((s,z)=>s+z,0);
 const data=F.map((s,ix)=>{let dd=Number(s.D);need(Number.isInteger(dd)&&dd>0&&dd<=5000&&s.b.length<=3,"small integral priority arithmetic");let caps=[...s.v.map(Number),...s.b.map(z=>Number(z[1]))],ms=[...J.R,...s.b.map(z=>z[0])];need(caps.every(z=>Number.isSafeInteger(z)&&z>=0)&&caps.reduce((s,z)=>s+z,0)===29*dd,'caps');function take(scores, m,p){need(scores.every(Number.isSafeInteger),"non-integral priority");let o=caps.map((_,i)=>i).sort((i,j)=>scores[i]-scores[j]||Number(!(m>>i&1))-Number(!(m>>j&1))||Number(i!==p)-Number(j!==p)||i-j),r=29*dd/2,x=caps.map(()=>0);for(let i of o){x[i]=Math.min(r,caps[i]);r-=x[i]}need(!r,'greedy feasible');return x}function adjTo(x){return ms.map(a=>x.reduce((s,z,i)=>s+((a&ms[i])===0?z:0),0))}
 let X=pol.map(([m,p,r],h)=>{let base=ms.map((_,i)=>i===p?r:i<11?(m>>i&1)*2*J.wt[i]:0),x=take(adjTo(base),m,p);{let y=take(adjTo(base.map((v,i)=>9*dd*v+2*x[i])),m,p);const t=recipes[h][3];x=x.map((z,i)=>(4-t)*z+t*y[i])}let f=4;need(x.reduce((s,v)=>s+v,0)*2===29*dd*f&&x.every((v,i)=>v>=0&&v<=f*caps[i]),'physical half');return x});return {D:4*dd,X,ms};});
 const B=data.map(s=>Object.fromEntries(masklist.map(mask=>[mask,s.X.map(x=>x.reduce((t,z,i)=>t+((mask&s.ms[i])===0?z:0),0))]))),Npoints=data.length, length=Npoints*(Npoints+1)/2;
 const H=new Array(length),degree=Array(Npoints);let positive=0;
 for(let a=0,pos=0;a<Npoints;a++)for(let b=0;b<=a;b++,pos++){
   let aa=data[a],bb=data[b],sum=0,big=0n;
   for(let k=0;k<pol.length;k++)for(let i=0;i<bb.ms.length;i++){
      const x=bb.X[k][i],y=B[a][bb.ms[i]][k],z=x*y*weights[k];
      if(Number.isSafeInteger(z)&&Number.isSafeInteger(sum+z))sum+=z;
      else{big+=BigInt(sum)+BigInt(x)*BigInt(y)*BigInt(weights[k]);sum=0;}
   }
   H[pos]=(BigInt(sum)+big)*BigInt(Cden)-(1682n*BigInt(nf)*BigInt(Cnum))*BigInt(aa.D)*BigInt(bb.D);
   if(a===b){degree[a]=-H[pos];if(degree[a]<=0n)throw Error('Nonnegative diagonal at '+a)}
   else if(H[pos]>0n)positive++;
 }
 return {H,N:Npoints,degree,positive,rows:pol.length,
   boxes:data.reduce((s,q)=>s+q.X.length*q.ms.length,0)};
}

function verifyGram(matrix,certificate) {
 const {N,H}=matrix,allowed=certificate.index,T=new Map;
 if(allowed.length!==certificate.coordinates.length||new Set(allowed).size!==allowed.length)throw Error('Repeated or missing Gram row');
 const scale=BigInt(certificate.scale);if(scale<=0n)throw Error('Invalid integer Gram denominator');
 allowed.forEach((i,k)=>{
   if(!Number.isInteger(i)||i<0||i>=N||certificate.coordinates[k].length!==certificate.dim)throw Error('Gram coordinate shape');
   T.set(i,certificate.coordinates[k].map(BigInt));
 });
 let maximum=null,closest=[],positive=0,gramEntries=0,rows=new Set;
 for(let a=0,pos=0;a<N;a++)for(let b=0;b<=a;b++,pos++){
   let h=H[pos],v=h*scale*scale;
   if(h>0n){positive++;rows.add(a);rows.add(b)}
   if(T.has(a)&&T.has(b)){
     const x=T.get(a),y=T.get(b);
     for(let j=0;j<x.length;j++)v+=x[j]*y[j];
     gramEntries++;
   }
   if(v>0n)throw Error('Positive residual at '+a+', '+b);
   if(maximum===null||v>maximum){maximum=v;closest=[a,b]}
 }
 if(rows.size!==allowed.length||allowed.some(i=>!rows.has(i)))throw Error('Registered active set changed');
 return {all_entries:H.length,positive_coefficients:positive,gram_rows:T.size,gram_columns:certificate.dim,
         gram_inner_products:gramEntries,integer_scale:certificate.scale,largest_residual:String(maximum),closest};
}

function verifyEighteen(J,families,packet){
 const H=[417,834,676,360,720],all=[];
 for(let m=0;m<2048;m++)if(J.edges.every(([i,j])=>!((m>>i&1)&&(m>>j&1))))all.push(m);
 for(let i=0;i<11;i++)for(let j=0;j<11;j++){const z=J.R.reduce((s,_,k)=>s+((J.R[i]>>k)&1)*J.ten_times_inverse[k][j],0);if(z!==10*Number(i===j))throw Error('Inverse matrix mismatch')}
 for(let flip of [0,1])for(let t=0;t<5;t++){const pi=i=>i===10?10:5*Math.floor(i/5)+(5+t+(flip?-i%5:i%5))%5,renumber=m=>J.R.reduce((z,_,i)=>z+((m>>i)&1)*(1<<pi(i)),0);if(J.R.some((r,i)=>renumber(r)!==J.R[pi(i)]||J.wt[i]!==J.wt[pi(i)])||H.some((r,h)=>renumber(r)!==H[(5+t+(flip?-h:h))%5]))throw Error('Dihedral action mismatch')}
 const score=r=>J.wt.reduce((z,w,i)=>z+w*((r>>i)&1),0);
 if(all.length!==103||all.filter(r=>score(r)===9).sort((a,b)=>a-b).join()!==H.slice().sort((a,b)=>a-b).join())throw Error('Hard masks differ');
 const forbidden=[];
 for(const f of families.filter(f=>f.exhibited_bad_signatures.length===4)){
   let w=f.mark_weights.reduce((s,t)=>s+t,0)+4*f.witness_weights;
   if(w!==f.total||f.max_incidence*53!==18*w||f.mark_weights.some(v=>v<0)||f.witness_weights<0)throw Error('Invalid four-mask threshold');
   function incidence(r){
    return f.mark_weights.reduce((a,w,i)=>a+w*((r>>i)&1),0)+f.witness_weights*f.exhibited_bad_signatures.filter(v=>(r&v)===0).length;
   }
   if(all.some(r=>incidence(r)>f.max_incidence)||!f.exhibited_bad_signatures.some(r=>incidence(r)<f.max_incidence))throw Error('Physical strictness failed');
   const m=H.reduce((z,r,i)=>z+(f.exhibited_bad_signatures.includes(r)?1<<i:0),0);
   forbidden.push(m);
 }
 if(new Set(forbidden).size!==5)throw Error('Expected all five four-mask exclusions');
 const counts=packet.branches.map(()=>0),cover=[];
 const sym=(m,t,flip)=>H[(5+t+(flip?-H.indexOf(m):H.indexOf(m)))%5];
 for(let m=0;m<32;m++){
   if(forbidden.some(s=>(m&s)===s)){cover.push(-1);continue}
   const active=H.filter((_,i)=>(m>>i&1));let hit=-1;
   for(let f=0;f<packet.branches.length&&hit<0;f++)for(let t=0;t<5&&hit<0;t++)for(let flip of [false,true]){
     const cur=active.map(r=>sym(r,t,flip)),b=packet.branches[f];
     if(cur.every(r=>b.allowed.includes(r))&&b.guards.every(r=>cur.includes(r))){hit=f;break}
   }
   if(hit<0)throw Error('Uncovered hard-support mask '+m);counts[hit]++;cover.push(hit);
 }
 if(packet.threshold.join()!=='18,53'||packet.cap.join()!=='999,50000')throw Error('Changed threshold or cap');
 const {V}=jinPoly(J);
 const results=packet.branches.map((b,idx)=>{
   if(b.recipes.some(([m,p,r,t,w])=>!J.two_unit_endpoint_enumeration[29].attainers.some(v=>v[0]===m&&v[1]===p&&v[2]===r)||!Number.isInteger(t)||t<0||t>4||!Number.isInteger(w)||w<=0))throw Error('Invalid lottery');
   const base=exactHull(J,V,8,53,b.allowed),F=b.guards.length?base.guarded(base.F,b.guards).out:base.F;
   const K=integerRows(J,F,b.recipes,999,50000),result=verifyGram(K,b.gram);
   if(idx===0){const altered={...b.gram,coordinates:b.gram.coordinates.map((v,i)=>i===0?v.map(()=>'0'):v)};let rejected=false;try{verifyGram(K,altered)}catch(e){rejected=String(e).includes('Positive residual')}if(!rejected)throw Error('Zeroed genuine Gram row passed negative control')}
   return {name:b.name,number_of_support_patterns:counts[idx],original_coefficient_generators:base.original,
     nonnegative_supply_vertices:base.F.length,guarded_supply_vertices:F.length,lottery_rows:b.recipes.length,
     total_integer_multiplicity:b.recipes.reduce((z,r)=>z+r[4],0),checked_half_box_coordinates:K.boxes,...result};
 });
 return {threshold:'18/53',non_three_colorable_cap:'999/50000',unrestricted_chromatic_cap:'1/50',support_pattern_assignment:cover,results};
}

const result = verifyEighteen(read('verified-jin.json').data, read('marked-families.json'), read('eighteen-gram.json'));
if (JSON.stringify(result) !== JSON.stringify(read('verified-jin-eighteen.json'))) throw Error('Final registered result differs');
console.log(JSON.stringify(result, null, 2));
