import fs from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import base from '../cremona-origins/common-origin-gcd.cjs';
import census from '../cremona-origins/cremona-origin-census.cjs';
import {ellipticRatios,latticeLower,sqrtFloor} from '../sadowski-special-fibers/archimedean_tools.mjs';
const {compatibleSubsets}=base,{fiveCharts}=census;
function abs(n){return n<0n?-n:n;}
function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
function rat(n,d=1n){if(d<0n){n=-n;d=-d}const g=gcd(n,d);return[n/g,d/g]}
function plus([n,d],[m,e]){return rat(n*e+m*d,d*e)}
function minus([n,d],[m,e]){return rat(n*e-m*d,d*e)}
function times([n,d],[m,e]){return rat(n*m,d*e)}
function over([n,d],[m,e]){return rat(n*e,d*m)}

function createModel(line){
 const w=line.split(' '),[a1,a2,a3,a4,a6]=w[3].slice(1,-1).split(',').map(BigInt),rank=Number(w[4]);
 const A=a1*a1+4n*a2,B=8n*(a1*a3+2n*a4),C=16n*(a3*a3+4n*a6);
 const coords=w.slice(6).map(q=>{const [a,b,c]=q.slice(1,-1).split(':').map(BigInt);return[rat(4n*a,c),rat(8n*b+4n*a1*a+4n*a3*c,c)];});
 const br=coords.slice(rank).map(p=>{if(p[1][0]!==0n||p[0][1]!==1n)throw Error('2-torsion');return p[0][0];});
 br.push(-A-br[0]-br[1]);br.sort((x,y)=>x<y?-1:1);
 if(br.some(t=>((t+A)*t+B)*t+C!==0n))throw Error('roots');
 const e=br[0],roots=br.map(t=>t-e),gens=coords.slice(0,rank).map(([x,y])=>[minus(x,rat(e)),y]);
 for(const [x,y] of gens){if(minus(times(y,y),roots.map(e=>minus(x,rat(e))).reduce(times))[0])throw Error('point');}
 return {label:w.slice(0,3).join(''),roots,gens,rank};
}
function modelOps(roots){
 const A=-roots[1]-roots[2],B=roots[1]*roots[2];
 function add(P,Q){if(!P)return Q;if(!Q)return P;const [x,y]=P,[u,v]=Q;let s;
  if(x[0]*u[1]===u[0]*x[1]){if(y[0]*v[1]+v[0]*y[1]===0n)return null;
   s=over(plus(plus(times(rat(3n),times(x,x)),times(rat(2n*A),x)),rat(B)),times(rat(2n),y));}
  else s=over(minus(v,y),minus(u,x));const z=minus(minus(minus(times(s,s),rat(A)),x),u);
  return [z,minus(times(s,minus(x,z)),y)];}
 function bits(P){let [n,d]=P[0];for(let j=0;j<6;j++){const f=(n*n-B*d*d)**2n,g=4n*n*d*(n*n+A*n*d+B*d*d),v=gcd(f,g);n=f/v;d=g/v;if(d<0n){d=-d;n=-n;}}
  const H=abs(n)>d?abs(n):d;return H.toString(2).length;}
 return {A,B,add,bits};
}
function gramBounds(M){const {roots,gens,rank}=M,{A,B,add,bits}=modelOps(roots),C=1n+2n*B+B*B;
 if(C>=10n**18n||4n*(1n-A+B)>=10n**18n)throw Error('duplication ceiling');const H=[],gp=[];
 function enclosure(P){const n=BigInt(bits(P)),D=24576n*10000n;
  return [(1000n*(3n*(n-1n)*6931n-308n*10000n))/D,(1000n*(3n*n*6932n+42n*10000n)+D-1n)/D];}
 for(let i=0;i<rank;i++){H.push(enclosure(gens[i]));gp.push([]);for(let j=0;j<=i;j++){if(i===j){gp[i][j]=H[i];continue;}const h=enclosure(add(gens[i],gens[j])),z=h[0]-H[i][1]-H[j][1],v=h[1]-H[i][0]-H[j][0];gp[i][j]=[(z-(z<0n?1n:0n))/2n,(v+(v>0n?1n:0n))/2n];}}
 function positive(t){
   for(let mask=0;mask<64;mask++){const a=gp[0][0][mask&1]-t,b=gp[1][0][(mask>>1)&1],c=gp[1][1][(mask>>2)&1]-t,d=gp[2][0][(mask>>3)&1],e=gp[2][1][(mask>>4)&1],f=gp[2][2][(mask>>5)&1]-t;
    if(a<=0n||a*c-b*b<=0n||a*c*f+2n*b*d*e-a*e*e-c*d*d-f*b*b<=0n)return false;}return true;
 }
 let lo=0n,hi=10000n;while(hi-lo>1n){const t=(lo+hi)/2n;if(positive(t))lo=t;else hi=t;}
 if(lo===0n)throw Error('failed height');return {spectrumMilli:String(lo),gramMilli:gp.map(row=>row.map(a=>a.map(String)))};
}
function productAngles(M,prec){
 const {roots,gens}=M,{add}=modelOps(roots),[u,y]=add(gens[0],gens[0]);if(u[0]<=roots[2]*u[1])throw Error('double component');
 const values=roots.map(e=>over(y,minus(u,rat(e)))).map(([n,d])=>rat(abs(n),d));
 const lcm=(a,b)=>a*b/gcd(a,b),scale=values.reduce((s,x)=>lcm(s,x[1]),1n);
 const abc=values.map(([n,d])=>n*(scale/d)).sort((a,b)=>a<b?-1:1);
 const sc=scale*scale;const encoding=([n,d])=>d===1n?String(n):n+'/'+d;
 const ps=gens.map(([x,v])=>[encoding(times(rat(sc),minus(x,u))),encoding(times(rat(sc*scale),v))]);
 const ans=ellipticRatios({coefficients:abc.map(String),points:ps},prec,70);
 const origPeriod=ans.period.map(x=>x*scale);return {...ans,period:origPeriod};
}
function exhaustiveSmallRanks(M,proof){
 const {roots,gens,rank}=M,{add}=modelOps(roots),gram=proof.h.gramMilli.map(row=>row.map(p=>p.map(BigInt))),S=10n**775n,Q=10n**10n;
 const digits=proof.theta.map((v,i)=>{const a=BigInt(v[0])*Q/S,b=BigInt(v[1])*Q/S;if(a!==b)throw Error('angle rounding');const yy=add(gens[i],gens[i])[1][0];return yy>0n?a:-a;});
 const cap=16,scale=gcd(roots[1],roots[2]),p=roots[1]/scale,q=roots[2]/scale,eligible=new Map();
 const power=gens.map(G=>{const v=[null];for(let i=1;i<=cap;i++)v.push(add(v.at(-1),G));return v;});
 const fetch=(i,j)=>{const v=power[i][Math.abs(j)];return j>=0||!v?v:[v[0],rat(-v[1][0],v[1][1])];};
 const counts={words:0,phaseEliminated:0,exactWords:0,admissible:0,eligible:[]};
 for(let i=0;i<=cap;i++)for(let j=i? -cap:0;j<=cap;j++)for(let k=(i||j)?-cap:0;k<=cap;k++){
  const w=[i,j,k],ns=w.map(BigInt);counts.words++;
  let lower=0n;for(let a=0;a<3;a++)for(let b=0;b<=a;b++){const t=(a===b?1n:2n)*ns[a]*ns[b];lower+=t*gram[a][b][t>=0n?0:1];}
  const m=ns.reduce((s,z,i)=>s+z*digits[i],0n),rem=(m%Q+Q)%Q,err=ns.reduce((s,z)=>s+abs(z),0n);
  const phase=(rem*2n<Q?rem:Q-rem)-err;
  if(phase>0n){const bound=roots[2]+(200n*Q)**2n/(phase*phase)+1n,logbound=694n*BigInt(bound.toString(2).length)+7000n;
   if(lower>logbound){counts.phaseEliminated++;continue;}}
  counts.exactWords++;const P=add(add(fetch(0,i),fetch(1,j)),fetch(2,k));
  for(let t=-1;t<3;t++){let x=P?.[0];if(t>=0){if(!x)x=rat(roots[t]);else{const [n,d]=x,e=roots[t],v=n-e*d;if(!v)x=null;else x=rat(e*v+d*(e-roots[(t+1)%3])*(e-roots[(t+2)%3]),v);}}
    if(!x)continue;const [n,d]=rat(x[0],x[1]*scale);if(n<=2n*q*d||q*(q-p)*d*d>=p*n)continue;
    const key=String([n,d]);if(eligible.has(key))throw Error('duplicate eligible point');eligible.set(key,[n,d]);counts.admissible++;counts.eligible.push([i,j,k,t,String(n),String(d)]);
  }
 }
 const pool={roots:[0n,p,q],values:[...eligible.values()]},statistics=compatibleSubsets(pool,6);
 return {...counts,normalizedRoots:[String(p),String(q)],compatible:statistics.counts,five:fiveCharts(pool)};
}
function reconstructRankCharts(r){
 const [p,q]=r.normalizedRoots.map(BigInt),models=new Map;let divs=0,quot=0,pass=0,squares=0;
 const vals=r.eligible.map(x=>x.slice(4).map(BigInt)),max=vals.reduce((v,p)=>v>p[0]?v:p[0],1n);if(max>9007199254740991n)throw Error('factor size');const size=Number(sqrtFloor(max))+1;
 const composite=new Uint8Array(size+1),pr=[];
 for(let i=2;i<=size;i++)if(!composite[i]){pr.push(i);if(i<=size/i)for(let j=i*i;j<=size;j+=i)composite[j]=1;}
 function factor(n,fs){n=Number(n);for(const a of pr){if(a>n/a)break;if(n%a)continue;let k=0;while(n%a===0){n/=a;k++;}fs.set(a,(fs.get(a)||0)+k);}if(n>1)fs.set(n,(fs.get(n)||0)+1);}
 for(const [n,d] of vals){const fs=new Map;factor(n,fs);factor(n-p*d,fs);const ds=[1n];for(const [v,exp] of fs){let f=1n;const lim=ds.length;for(let t=0;t<exp;t++){f*=BigInt(v);for(let j=0;j<lim;j++)ds.push(f*ds[j]);}}divs+=ds.length;
  for(const e of ds){if(e>=n||(n-e)%(p*d))continue;const k=(n-e)/(p*d);if(k<2n||k*q*d>=n)continue;quot++;
   if(k*(n-p*d)%e||k*(n-q*d)%(n-k*q*d))continue;pass++;const j=k*(n-p*d)/e,l=k*(n-q*d)/(n-k*q*d),rad=k*j*l,y=sqrtFloor(rad);if(y*y!==rad)continue;squares++;
   const x=gcd(gcd(k-1n,j-1n),l-1n),abc=[k-1n,j-1n,l-1n].map(v=>v/x),key=String(abc);
   if(abc.reduce((v,a)=>v*(1n+a*x),1n)!==rad)throw Error('original square');
   const origin=rat(n,d*k).map(String);let m=models.get(key);if(!m){m={abc:abc.map(String),origin,marks:[]};models.set(key,m);}
   if(String(m.origin)!==String(origin))throw Error('origin ambiguity');m.marks.push([x,y].map(String));
  }
 }return{divs,quot,pass,squares,models:[...models.values()]};
}
function solve(line){
 const model=createModel(line),h=gramBounds(model),a=productAngles(model,775),S=10n**775n;
 if(a.period[0]*100n<=S||BigInt(h.spectrumMilli)<320n||model.roots[2]>=5000n)throw Error('uniform parameter ceiling');
 const p=model.roots[1],q=model.roots[2];if(q>=10000n*(q-p))throw Error('period ratio ceiling');
 const ji=rat(256n*(p*p-p*q+q*q)**3n,p*p*q*q*(q-p)**2n);if(ji.some(n=>abs(n)>10n**40n))throw Error('j height ceiling');
 const runs=[[740,180],[18,3],[13,2]].map(v=>latticeLower(a,...v));
 const proof={label:model.label,h,roots:model.roots.map(String),period:a.period.map(String),theta:a.theta.map(r=>r.map(String)),runs};
 const range=exhaustiveSmallRanks(model,proof),charts=reconstructRankCharts(range);return {line,proof,range,charts};
}
const cert=JSON.parse(fs.readFileSync(new URL('all-origins-rank-three.json',import.meta.url)));
if(!process.argv[2])throw Error('Pass the pinned ecdata checkout');
const rows=[];
for(const [file,digest] of cert.gens){const b=fs.readFileSync(join(process.argv[2],'allgens',file));assert.equal(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex'),digest);for(const s of b.toString('ascii').trimEnd().split('\n'))if(/\] 3 \[2,/.test(s))rows.push(s);}
assert.deepEqual(rows,cert.cases.map(c=>c.line));for(let j=0;j<rows.length;j++)assert.deepEqual(solve(rows[j]),cert.cases[j]);
console.log('Verified every rational chart on all twenty rank-three split curves.');
