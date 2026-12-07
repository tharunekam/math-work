function nineTypes(r){
 const [mu,mv,d,f,C,h,tu,tv,au,av]=r,du=au+h,dv=av+h,CM=[0,1,3][C],types=[];
 for(const u of [1,2,3])for(const v of [1,2,3])types.push([u,v]);const c=Array(9).fill(0),x=Array(9).fill(0);
 let trials=0,pass=0,patterns=[];
 function subsets(i,left){if(i<9){const hi=(CM&types[i][0]&types[i][1])?0:Math.min(left,c[i]);for(let a=0;a<=hi;a++){x[i]=a;subsets(i+1,left-a);}return;}
  if(left||c[8]-x[8]<h)return;trials++;let U=h,V=h,uv=2*h;
  for(let j=0;j<9;j++)for(let k=j;k<9;k++){
   const p=j===k?c[j]*(c[j]-1)/2:c[j]*c[k],q=j===k?x[j]*(x[j]-1)/2:x[j]*x[k],
     a=types[j][0]&types[k][0],b=types[j][1]&types[k][1];
   const m=Math.max(2-Number(!!(a&1))-Number(!!(b&1)),2-Number(!!(a&2))-Number(!!(b&2)));
   uv+=p*m-q*Math.max(0,m-1);if(a!==3)U+=p;if(b!==3)V+=p;
  }
  if(U>=mu-d&&V>=mv-d&&uv>=mu+mv-2*d){pass++;patterns.push({c:[...c],x:[...x],cap:uv});}
 }
 function parts(i,left,a,b){if(a<0||b<0||a>left||b>left)return;
 if(i===9){if(!left&&!a&&!b&&c[8]>=2*h)subsets(0,f);return;}
 for(let n=0;n<=left;n++){c[i]=n;parts(i+1,left-n,a-(types[i][0]===3?n:0),b-(types[i][1]===3?n:0));}}
 parts(0,12,du,dv);return {trials,pass,patterns};
}

function costs(d,P){const u=[],v=[],x=[],ty=[];for(let k=0;k<9;k++)for(let j=0;j<P.c[k];j++){u.push(1+(k/3|0));v.push(1+k%3);x.push(j<P.x[k]);ty.push(k);}const st=[],idx=Array.from({length:12},()=>new Int8Array(12)),M=[],tag=[];for(let i=0;i<12;i++)for(let j=i+1;j<12;j++){const ar=[];for(let c of [1,2])for(let lu=0;lu<=1;lu++)for(let lv=0;lv<=1;lv++){if(x[i]&&x[j]&&lu&&lv||lu&&(c&u[i]&u[j])||lv&&(c&v[i]&v[j]))continue;ar.push({s:c|lu*4|lv*8,l:lu+lv});}idx[i][j]=idx[j][i]=st.length;M.push(Math.max(...ar.map(q=>q.l)));st.push(ar);}const triple=[],ti=new Int16Array(4096);ti.fill(-1);for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++){const p=idx[i][j],q=idx[j][k],r=idx[k][i],cap=M[p]+M[q]+M[r];let max=-1;for(let a of st[p])for(let b of st[q])for(let c of st[r])if(!(a.s&b.s&c.s))max=Math.max(max,a.l+b.l+c.l);if(max<0)throw Error('no possible triangle');const mask=1<<i|1<<j|1<<k;ti[mask]=triple.length;triple.push({p:[p,q,r],mask,need:cap-max});}const slack=P.cap-2*(172-d),K=4095;let best=220;
for(let m=0;m<4096;m++){let order=0;for(let a=m;a;a&=a-1)order++;if(order<6)continue;const lim=[0,0,0,1,3,7,14,23,36,54,75,102,136][order],inside=[],outside=[];for(let t=0;t<220;t++)((triple[t].mask&m)===triple[t].mask?inside:outside).push(triple[t].need);
inside.sort((a,b)=>a-b);outside.sort((a,b)=>a-b);let i=0,a=0;for(;i<lim&&i<inside.length&&a+inside[i]<=(order-2)*slack;i++)a+=inside[i];best=Math.min(best,220-inside.length+i);}
const needs=triple.map(t=>t.need).sort((a,b)=>a-b);let count=0,z=0;while(count<220&&z+needs[count]<=10*slack)z+=needs[count++];best=Math.min(best,count);
const forced=triple.filter(t=>t.need).length,ub=Array(66).fill(0);for(let t of triple)if(t.need)for(let p of t.p)ub[p]++;
let greedyBound=220-forced+ub.sort((a,b)=>b-a).slice(0,slack).reduce((x,y)=>x+y,0);best=Math.min(best,greedyBound);return {best,forced,slack};}
function subsetLower(d){const cap=[0,0,0,1,3,7,14,23,36,54,75,102,136],C=Array.from({length:13},()=>Array(13).fill(0));for(let i=0;i<=12;i++){C[i][0]=C[i][i]=1;for(let j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];}
const lo={};for(let n=7;n<=12;n++){let m=12-n;const lim=Array.from({length:4},(_,i)=>C[n][3-i]*C[m][i]),coeff=[];
for(let a=0;a<=n;a++)for(let b=0;b<=m;b++)if(a+b>=4&&a+b<=11){const w=[];for(let i=0;i<4;i++)w.push(a>=3-i&&b>=i?C[n-3+i][a-3+i]*C[m-i][b-i]:0);coeff.push([w,cap[a+b]*C[n][a]*C[m][b]]);}
let found=false;for(let x=0;x<=lim[0]&&!found;x++)for(let z=0;z<=lim[2]&&!found;z++)for(let t=0;t<=lim[3]&&!found;t++){const y=d-x-z-t;if(y<0||y>lim[1])continue;if(coeff.every(([w,k])=>w[0]*x+w[1]*y+w[2]*z+w[3]*t<=k)){lo[n]=x;found=true;}}}return lo;}
function bichrom(n,mMax){const out=Array(mMax+1).fill(0),witness=[];function rec(t,last,stubs,S,T2,ds){if(t===n){if(stubs%2)return;const m=stubs/2;if(m>mMax)return;let st=0,tv=0;for(let i=0;i<n;i++){const d=ds[i],N=ds.filter((x,j)=>i!==j).reverse().slice(0,d),v=N.reduce((s,k)=>s+Math.max(0,k-1),0);st+=Math.max(0,d-1)*v;tv+=Math.max(0,d-2)*Math.min(d*(d-1)/2,Math.floor(v/2));}const ind=Math.max(0,Math.ceil(m*(m-1)/2-S-Math.min(T2,st)/2));const valid=Math.max(0,m*(m-1)/2-S-tv),dm=ds[n-1];const floor=Math.max(dm?Math.ceil(ind/dm):0,dm?Math.ceil(valid/Math.max(1,dm,2*dm-2)):0);const Q=Math.max(0,Math.ceil(m*(m-1)/2-S-T2/2)),M=ds[n-1],missing=M?Math.ceil(Q/M):0,k=m*(n-2)-S-Math.max(missing,floor);if(k>out[m]){out[m]=k;witness[m]={ds:[...ds],Q,missing,S,T2};}return;}for(let d=last;d<n&&stubs+d*(n-t)<=2*mMax;d++){ds.push(d);rec(t+1,d,stubs+d,S+d*(d-1)/2,T2+d*(d-1)*(d-1),ds);ds.pop();}}rec(0,0,0,0,0,[]);return {out,witness};}
function minoritySubset(P,d,lo,mix){const t=[],xin=[];for(let k=0;k<9;k++)for(let j=0;j<P.c[k];j++){t.push([1+(k/3|0),1+k%3]);xin.push(j<P.x[k]);}const loss=[];for(let i=0;i<12;i++)for(let j=i+1;j<12;j++){const a=t[i][0]&t[j][0],b=t[i][1]&t[j][1],bound=xin[i]&&xin[j]?1:2,red=Math.min(bound,2-!!(a&1)-!!(b&1)),blue=Math.min(bound,2-!!(a&2)-!!(b&2));loss.push([1<<i|1<<j,Math.max(0,red-blue),Math.max(0,blue-red)]);}for(let s=1;s<4096;s++){const n=s.toString(2).replace(/0/g,'').length;if(n<8)continue;for(let c=1;c<=2;c++){const w=[0,0,0];for(let r of loss)if((s&r[0])===r[0])w[r[c]]++;let z=P.cap-2*(172-d),k=Math.min(z,w[1]),m=w[0]+k+Math.min(w[2],(z-k)>>1),best=0;for(let e=0;e<=m;e++){const q=2*e/n|0,r=2*e-n*q,S=n*q*(q-1)/2+r*q;best=Math.max(best,(n-2)*e-S);}if(mix[n]&&m<mix[n].length)best=Math.min(best,Math.max(...mix[n].slice(0,m+1)));if(best<lo[n])return {s,n,c,m,best,lower:lo[n]};}}return null;}
function verify(){const lower={},mix={11:bichrom(11,14).out,12:bichrom(12,18).out},results={};if(Math.max(...mix[11].slice(0,13))!==84||Math.max(...mix[12])!==132)throw Error('mixed triple matching caps');
for(let d of [133,134]){const lo=subsetLower(d),P=nineTypes([172,172,d,d-126,1,0,1,1,6,6]),after=[],final=[],ledger=[];lower[d]=lo;for(let i=0;i<P.patterns.length;i++){const p=P.patterns[i],c=costs(d,p);if(c.best<d){ledger.push(['triangle',c.best]);continue;}after.push(i);const cut=minoritySubset(p,d,lo,mix);if(cut){ledger.push(['minority',cut]);continue;}final.push(i);
const z=p.c[0]===1&&p.c[5]===5&&p.c[7]===5&&p.c[8]===1&&p.x[0]===0&&p.x[8]===0;if(!z||p.cap!==92||d!==133||lo[11]<89)throw Error('unhandled survivor');const slack=p.cap-2*(172-d);if(slack!==14||mix[11].slice(0,13).some(x=>x>=lo[11])||10*(slack-13)>=133-102)throw Error('RR-spoke contradiction');ledger.push(['RR_spoke',slack]);}
const want=d===133?[868,368,14,2]:[332,133,2,0];if([P.trials,P.pass,after.length,final.length].some((x,j)=>x!==want[j]))throw Error('profile accounting');results[d]={full:P.trials,capacity:P.pass,after_triangle:after,after_minority:final,ledger};}
return {matching:mix,subset_lower:lower,results};}

const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
const output=verify();
assert.deepEqual(output,JSON.parse(fs.readFileSync(path.join(__dirname,'alternative-receipt.json'),'utf8')));
console.log(JSON.stringify(output.ledger ? Object.values(output.ledger).map(r=>r.tally) : Object.values(output.results).map(r=>[r.full,r.capacity,r.after_triangle.length,r.after_minority.length])));
