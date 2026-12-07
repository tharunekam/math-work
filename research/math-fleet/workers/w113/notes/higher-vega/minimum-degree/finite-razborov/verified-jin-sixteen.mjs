import {readFileSync} from 'node:fs';
const get=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const J=get('./verified-jin.json').data;
function jinPoly(J){const ids=[...Array(11).keys()],wt=J.wt,C=J.ten_times_inverse,adm=[];for(let m=0;m<2048;m++){if(!J.edges.every(([i,j])=>!((m>>i&1)&&(m>>j&1))))continue;let d=10-ids.reduce((s,i)=>s+(m>>i&1)*wt[i],0);if(d)adm.push([m,d])}
const V=[{kind:'origin',den:1,z:wt.map(()=>0)}];for(let j of ids)V.push({kind:'mark',j,den:10*wt[j],z:ids.map(i=>29*C[i][j]-wt[i]*wt[j])});for(let [m,d] of adm)V.push({kind:'row',m,d,den:10*d,z:ids.map(i=>-29*ids.reduce((s,j)=>s+((m>>j)&1)*C[i][j],0)-wt[i]*d)});
const policies=J.two_unit_endpoint_enumeration[29].attainers.map(([m,p,r])=>({m,p,fam:r,r,base:ids.map(i=>i===p?r/2:((m>>i)&1)*wt[i])}));
return {V,policies};}
function replay15(J,original){const ids=Array.from({length:11},(_,j)=>j),H=[417,834,676,360,720],legal=[];for(let r=0;r<2048;r++)if(J.edges.every(([i,j])=>!((r>>i&1)&&(r>>j&1))))legal.push(r);
const defect1=legal.filter(r=>J.wt.reduce((s,w,i)=>s+w*(r>>i&1),0)===9).sort((a,b)=>a-b);
if(defect1.join()!==[...H].sort((a,b)=>a-b).join())throw Error('wrong all deficit-one signatures');let total=0;for(let f of original){let W=f.mark_weights.reduce((a,b)=>a+b,0)+f.witness_weights*f.exhibited_bad_signatures.length;if(W!==f.total||W*f.minimum_degree_upper[0]!==f.max_incidence*f.minimum_degree_upper[1]||f.mark_weights.some(w=>w<0))throw Error('wrong dual');const seen=r=>ids.reduce((s,i)=>s+(r>>i&1)*f.mark_weights[i],0)+f.witness_weights*f.exhibited_bad_signatures.filter(v=>(r&v)===0).length;for(let r of legal){if(seen(r)>f.max_incidence)throw Error('physical row');total++}
 if(f.mask===31&&f.exhibited_bad_signatures.some(r=>seen(r)!==f.max_incidence-10))throw Error('five-row strictness');
 if(f.exhibited_bad_signatures.length===2){let ix=H.map((r,i)=>f.exhibited_bad_signatures.includes(r)?i:undefined).filter(x=>x!==undefined);if((ix[1]-ix[0])%5===2||(ix[1]-ix[0])%5===3){if(f.minimum_degree_upper.join()!=='14,41'||f.exhibited_bad_signatures.some(r=>seen(r)!==f.max_incidence-5))throw Error('nonconsecutive pair strictness')}}}
return {legal_profiles:legal.length,all_signature_families:original.length,row_inequalities:total,strictness_on_every_opposite_pair:true};}
function exactHull(J,V,num,den,allowed){const ids=Array.from({length:11},(_,i)=>i),H=[417,834,676,360,720],N=BigInt,abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a),need=(v,s)=>{if(!v)throw Error(s)};
function normalize(den,v,b,p){const vals=[...v,...b.map(z=>z[1])],g=vals.reduce(gcd,den);den/=g;const f=den%2n?2n:1n;return {D:den*f,v:v.map(z=>z/g*f),b:b.map(([m,z])=>[m,z/g*f]).filter(k=>k[1]>0n),p}}
function comb(P,coef,p){let D=P.reduce((s,x,i)=>s+coef[i]*x.D,0n),v=ids.map(k=>P.reduce((s,x,i)=>s+coef[i]*x.v[k],0n)),B={};P.forEach((x,i)=>x.b.forEach(([m,z])=>B[m]=(B[m]||0n)+coef[i]*z));return normalize(D,v,Object.entries(B).map(([m,z])=>[Number(m),z]),p)}
const old=V.map((x,j)=>({x,j})).filter(({x})=>!H.includes(x.m)||allowed.includes(x.m)).map(({x,j})=>{let D=N(2*den*x.den),v=ids.map(i=>D*N(J.wt[i])+N(2*num*x.z[i])),b=x.kind==='row'?[[x.m,N(2*num*29*x.den/x.d)]]:[];return normalize(D,v,b,[j])}),neg=old.filter(s=>s.v.some(z=>z<0n)),F=old.filter(s=>s.v.every(z=>z>=0n));let combos=0;
function det(A){if(!A.length)return 1n;if(A.length===1)return A[0][0];return A[0].reduce((s,x,i)=>s+(i%2?-1n:1n)*x*det(A.slice(1).map(row=>row.filter((_,j)=>j!==i))),0n)}
const axes=neg.map(s=>{const a=ids.filter(i=>s.v[i]<0n);need(a.length===1,'one negative coordinate');return a[0]});need(new Set(axes).size===axes.length,'one negative generator per active facet');
for(let h=1;h<2**neg.length;h++){const sel=neg.filter((_,i)=>h>>i&1),ax=axes.filter((_,i)=>h>>i&1);for(let b of old){if(sel.includes(b))continue;let P=[...sel,b],M=ax.map(i=>P.map(s=>s.v[i])),c=P.map((_,i)=>(i%2?-1n:1n)*det(M.map(row=>row.filter((_,j)=>j!==i))));if(c.every(q=>q<0n))c=c.map(z=>-z);if(c.some(q=>q<=0n))continue;let s=comb(P,c,P.map(t=>t.p[0]));if(s.v.some(z=>z<0n))continue;F.push(s);combos++}}
function guarded(F,R){const w=F.map(s=>N(den)*R.reduce((sum,m)=>sum+s.v.reduce((a,z,i)=>a+((J.R[i]&m)===0?z:0n),0n)+s.b.reduce((a,[r,z])=>a+((r&m)===0?z:0n),0n),0n)-N(R.length*(10*den-num))*s.D),out=F.filter((s,i)=>w[i]>=0n),P=[],M=[];w.forEach((x,i)=>{if(x>0n)P.push(i);if(x<0n)M.push(i)});for(let a of P)for(let b of M)out.push(comb([F[a],F[b]],[-w[b],w[a]],[a,b]));return {out,positive:P,negative:M.length};}
return {F,neg:neg.map(s=>s.p),original:old.length,combos,guarded};}
function exactMixture(J,F,kind,Cnum=1,Cden=50){
 const I=Array.from({length:11},(_,i)=>i),masklist=[...new Set(F.flatMap(q=>q.b.map(z=>z[0])).concat(J.R))],N=BigInt,need=(v,s)=>{if(!v)throw Error(s)},gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a),red=(a,b)=>{const g=gcd(a,b);return [a/g,b/g]},add=(x,y)=>red(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),less=(x,y)=>x[0]*y[1]<x[1]*y[0],fmt=x=>x.join('/');
 const pol=J.two_unit_endpoint_enumeration[29].attainers.filter(z=>kind==='guarded'?z[2]===3:true),weights=pol.map(z=>kind==='guarded'?1:z[2]===3?9:1),nf=weights.reduce((s,z)=>s+z,0);
 const data=F.map((s,ix)=>{let dd=Number(s.D),caps=[...s.v.map(Number),...s.b.map(z=>Number(z[1]))],ms=[...J.R,...s.b.map(z=>z[0])];need(caps.every(z=>Number.isSafeInteger(z)&&z>=0)&&caps.reduce((s,z)=>s+z,0)===29*dd,'caps');function take(scores, m,p){let o=caps.map((_,i)=>i).sort((i,j)=>scores[i]-scores[j]||Number(!(m>>i&1))-Number(!(m>>j&1))||Number(i!==p)-Number(j!==p)||i-j),r=29*dd/2,x=caps.map(()=>0);for(let i of o){x[i]=Math.min(r,caps[i]);r-=x[i]}need(!r,'greedy feasible');return x}function adjTo(x){return ms.map(a=>x.reduce((s,z,i)=>s+((a&ms[i])===0?z:0),0))}
 let X=pol.map(([m,p,r])=>{let base=ms.map((_,i)=>i===p?r:i<11?(m>>i&1)*2*J.wt[i]:0),x=take(adjTo(base),m,p);if(kind==='dominated'){let y=take(adjTo(base.map((v,i)=>9*dd*v+2*x[i])),m,p);x=x.map((z,i)=>3*z+y[i])}let f=kind==='dominated'?4:1;need(x.reduce((s,v)=>s+v,0)*2===29*dd*f&&x.every((v,i)=>v>=0&&v<=f*caps[i]),'physical half');return x});return {D:dd*(kind==='dominated'?4:1),X,ms};});
 const di=F.map(()=>null),rows=F.map(()=>[0n,1n]),c=[N(Cnum),N(Cden)],B=data.map(s=>Object.fromEntries(masklist.map(mask=>[mask,s.X.map(x=>x.reduce((t,z,i)=>t+((mask&s.ms[i])===0?z:0),0))])));let max=[0n,1n],arg=[],pairs=0,E=[],min=null,overflow=0;
 for(let a=0;a<data.length;a++)for(let b=0;b<=a;b++){let aa=data[a],bb=data[b],s=0,sbig=0n;for(let k=0;k<pol.length;k++)for(let i=0;i<bb.ms.length;i++){let x=bb.X[k][i],y=B[a][bb.ms[i]][k],z=x*y*weights[k];if(!Number.isSafeInteger(z)||!Number.isSafeInteger(s+z)){sbig+=N(s)+N(x)*N(y)*N(weights[k]);s=0;overflow++}else s+=z}
 const num=sbig+N(s),den=N(2*841*nf)*N(aa.D)*N(bb.D);if(less(max,[num,den])){max=red(num,den);arg=[a,b]}let dn=c[0]*den-num*c[1],dd=c[1]*den;if(kind==='guarded')need(dn>=0n,'guarded cut');if(a===b){di[a]=red(dn,dd);need(dn>=0n,'diagonal');}else if(dn<0n){let z=red(-dn,dd);rows[a]=add(rows[a],z);rows[b]=add(rows[b],z);E.push([a,b,fmt(z)])}pairs++}
 if(kind==='dominated'){for(let i=0;i<F.length;i++){let g=add(di[i],[-rows[i][0],rows[i][1]]);need(g[0]>=0n,'diagonal dominance at row '+i+' '+fmt(g));if(!min||less(g,min))min=g}}
 return {kind,points:F.length,distinct_policies:pol.length,mixture_row_multiplicities:weights,pairs,old_target:fmt(c),max_raw_mixed:fmt(max),arg,
  positive_offdiagonal_excess:E,minimum_diagonal_slack:min?fmt(min):null,maximum_denominator:Math.max(...data.map(s=>s.D)),checked_boxes:data.reduce((s,q)=>s+q.X.length*q.ms.length,0),number_overflow_fallbacks:overflow};
}
function support16(J,F){let H=[417,834,676,360,720],rot=(z,k)=>((z<<k)|(z>>(5-k)))&31,sub=(a,b)=>(a&b)===a,triples=Array.from({length:5},(_,k)=>rot(7,k)),spread=F.filter(f=>f.exhibited_bad_signatures.length===3&&!triples.includes(f.mask));if(spread.length!==5)throw Error('spread orbits');
for(let f of spread){if(f.minimum_degree_upper.join()!=='16,47')throw Error('threshold');if(!f.exhibited_bad_signatures.some(r=>J.wt.reduce((s,_,i)=>s+(r>>i&1)*f.mark_weights[i],0)+10*f.exhibited_bad_signatures.filter(m=>(r&m)===0).length<f.max_incidence))throw Error('physical strict witness')}
for(let m=0;m<32;m++)if(!spread.some(f=>sub(f.mask,m))&&!triples.some(t=>sub(m,t)))throw Error('support not classified');return spread.map(f=>f.mask);}
const families=get('./marked-families.json');
const incidence=replay15(J,families);
support16(J,families);
const {V}=jinPoly(J);
const a=exactHull(J,V,6,47,[417,834]);
const b=exactHull(J,V,6,47,[417,834,676]);
const c=b.guarded(b.F,[417,676]);
if(a.F.length!==394||b.F.length!==595||c.out.length!==1184||c.positive.join()!=='53,72'||c.negative!==589)throw Error('Unexpected polytope');
const report={threshold:'16/47',cap:'1999/100000',branches:[exactMixture(J,a.F,'dominated',1999,100000),exactMixture(J,c.out,'guarded',1999,100000)]};
if(JSON.stringify(report)!==JSON.stringify(get('./verified-jin-sixteen.json')))throw Error('16/47 actual certificate differs');
console.log(JSON.stringify({incidence,report},null,2));
