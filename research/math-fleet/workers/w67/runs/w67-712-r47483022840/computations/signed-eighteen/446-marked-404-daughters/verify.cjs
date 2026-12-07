function C(n,k){if(n<0||k<0||k>n)return 0;let v=1;for(let i=1;i<=k;i++)v=v*(n+1-i)/i;return Math.round(v);}
function initial(){const t={};for(let n=4;n<=19;n++)t[n]=[{e:1,b:C(n,3)+n-C(n-1,2)-2,a:Array.from({length:n},(_,d)=>C(d-1,2)+(d===n-1?1:0))}];return t;}
function coeff(n,r,d,j){return C(d,j)*C(n-1-d,r-1-j);}
function extended(n,r,cut,dmax){return {e:cut.e*C(n-3,r-3),a:Array.from({length:dmax+1},(_,d)=>cut.a.reduce((v,w,j)=>v+w*coeff(n,r,d,j),0)),b:cut.b*C(n,r)};}
function validSmall(r,e,h,A,D){
 const f=e-h;const F=[0,0,0,0,0,0,0,0,34,99,70,95,124,159,201,251,308,372];
 if([8,10,11,12,13,14,15,16,17].includes(r)&&f>F[r])return false;if(r===10&&e-2*h>66||r===11&&(e-2*h>90||f===95&&e!==100)||r===12&&(e-2*h>120||3*f-h>366||f===124&&e<=129))return false;
 const at=q=>D.filter(d=>d>=q).length;
 if(r===9&&e>=52&&at(4)>54-e||r===10&&e>=73&&(h<(e===75?6:4)||e===74&&h===5))return false;
 if(r===11&&(h<=3&&e>[90,93,94,96][h]||e>=100&&(h<({100:5,101:7,102:9}[e])||e===100&&h===6||e===101&&h===8||e>=101&&(at(6)>0||at(5)>102-e))))return false;
 if(r===12&&e>=133&&(h<(e>=135?12:10)||at(6)>1||e>=134&&(at(6)>0||at(5)>136-e)))return false;
 if(r===13&&(e>=171&&(h<({171:12,172:13,173:15,174:18}[e])||e>=172&&at(7)||e>=173&&at(6)>174-e||e===174&&at(5)>4)||e-2*h>156))return false;
 if(r===14&&e>=218&&(h<({218:91-A<=30?18:15,219:21,220:24}[e])||at(7)||e>=219&&at(6)>220-e))return false;
 if(r===15&&(2*e+A>(e===275?625:624)||e>=274&&A>75||e===273&&A>76||e>=273&&h<(e===273?27:30)||e===273&&[28,29].includes(h)))return false;
 if(r===17&&(e+A>503||2*e+A>907||e+2*A>603||e+3*A>704||e+2*A===603&&e!==401&&e!==403||e===401&&A===101&&(h!==29||D.some(t=>t!==5&&t!==6))||e===405&&(h<50||A>96)||e+A===503&&(e===403?h<31:e===404?h<32:true)))return false;
 if(r===18&&(e+A>595||2*e+A>1080||e+2*A>707||e+3*A>820||e+2*A===707&&e!==481&&e!==483||e>=485&&A>108||e===484&&A>=112||e+A===595&&e!==484&&e!==483||e-h>446))return false;
 if(r===16&&(2*e+A>756||e===335&&A>85||e===334&&A>88||e===333&&A>89||e===332&&A>91))return false;return true;
}
function strata(n,R,r,pool){const T=R.ds.at(-1),ps=[];for(let [k,L]of Object.entries(pool))if(+k<=r)for(let z of L)ps.push(extended(r,+k,z,T));const M=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,R.m15||275,R.m16||335,R.m17||405,R.m18||486,574],G=[0,0,0,0,0,0,0,0,1e3,1e3,1e3,195,260,331,421,525,646],kept=[],s=[],hist=Array(T+1).fill(0);
 function rec(lo,A,f){if(s.length<r){for(let d=lo;d<=Math.min(T,r-1);d++){s.push(d);hist[d]++;rec(d,A+d,f+C(d,2));hist[d]--;s.pop();}return;}
 if(A>C(r,2)||A<R.A-(n-1-(R.b||0))*(n-r))return;let j=0;for(let d of s){while(j<n&&R.ds[j]<d)j++;if(j===n||R.ds[j]>d+n-r)return;j++;}
 let sum=0;for(let j=1;j<=r;j++){sum+=s[r-j];if(sum>C(j,2)+j*(r-j))return;}
 let free=C(r,3)-f,top=Math.min(free,M[r],Math.floor(((G[r]||1e5)+free)/3));for(let z of ps)top=Math.min(top,Math.floor((z.b-hist.reduce((a,q,i)=>a+q*z.a[i],0))/z.e));
 for(let e=top;e>=0;e--){let h=free-e;if(h>R.H)break;if(!validSmall(r,e,h,A,s))continue;if(R.exact&&R.exact[r]&&e-h===R.exact[r][0]&&!R.exact[r][1].includes([e,A,s.join()].join('/')))continue;kept.push({e,h:hist.slice()});break;}
 }rec(0,0,0);return kept;}
function roots(R,pool){const D=R.ds,n=D.length,k=n-1,T=[...new Set(D)],N=T.map(d=>D.filter(t=>t===d).length),goals=new Map,out=[],cuts=[];for(let [r,ls]of Object.entries(pool))if(+r<=k)for(let q of ls)cuts.push(extended(k,+r,q,D.at(-1)));
 for(let [c,d]of T.entries()){let inc=Array(T.length).fill(0),opts=[];function rec(j){if(j<T.length){for(let i=0;i<=N[j]-(j===c);i++){inc[j]=i;rec(j+1);}return;}
 const b=k-d-inc.reduce((a,z)=>a+z,0);if(b<(R.b||0))return;const sub=[];for(let [j,t]of T.entries())for(let z=0;z<N[j]-(j===c);z++)sub.push(t-(z<inc[j]));sub.sort((a,b)=>a-b);
 const free=C(k,3)-sub.reduce((s,t)=>s+C(t,2),0),rf=C(k,2)-C(d,2)-T.reduce((s,t,j)=>s+inc[j]*(t-1),0),a=R.A-k+b;let max=Math.min(free,[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,R.m15||275,R.m16||335,405,486][k]);for(let z of cuts)max=Math.min(max,Math.floor((z.b-sub.reduce((v,t)=>v+z.a[t],0))/z.e));let yes=false;
 for(let p=Math.max(0,R.E-max);p<=rf;p++){let h=rf-p,e=R.E-p,H=R.H-h;if(H<0||H>R.H||!validSmall(k,e,H,a,sub)||p-h+d-b>(R.nextF??1e7)-(R.E-R.H)||R.exact&&R.exact[k]&&e-H===R.exact[k][0]&&!R.exact[k][1].includes([e,a,sub.join()].join('/')))continue;opts.push({d,p,h,b,inc:inc.slice(),sub});yes=true;}if(yes)goals.set(sub.join(),sub);
 }rec(0);out.push(opts);}return {T,N,L:out,goals:[...goals.values()]};}


const assert=require('node:assert/strict'),D=require('./proof.json');
function validProfileCut(o,R){const p=initial();for(const z of o.z.planes){const S=strata(R.ds.length,R,z.r,p);assert(S.length);for(let v of S)assert(z.e*v.e+v.h.reduce((s,k,j)=>s+k*z.a[j],0)<=z.b);p[z.r].push(z);}const n=R.ds.length,last=o.z.planes.at(-1);if(o.z.empty){assert.equal(strata(n,R,o.z.empty,p).length,0);return true;}const z=extended(n,last.r,last,R.ds.at(-1)),b=z.b-R.ds.reduce((sum,d)=>sum+z.a[d],0);if(o.z.cut)assert(z.e*R.E>b);return o.z.cut;}

const X=D.X,flat=new Map;for(const owner of D.full){const r=owner.r,P=initial();for(const c of owner.z.planes){const S=strata(17,r,c.r,P);for(const v of S)assert(c.e*v.e+c.a.reduce((a,x,i)=>a+x*v.h[i],0)<=c.b);P[c.r].push(c);}const g=roots(r,P),S=new Map(strata(17,r,16,P).map(v=>[v.h.join(),v.e]));
 for(const v of g.L.flat()){let h=Array(r.ds.at(-1)+1).fill(0);for(const d of v.sub)h[d]++;if(r.E-v.p>(S.get(h.join())??-1))continue;assert(v.h-2*v.b<=-2);if(v.h!==2*v.b-2)continue;const e=404-v.p,H=32-v.h,A=83+v.b,ds=v.sub;if(H<0||e-H>308||e-H===308&&!X[16][1].includes([e,A,ds.join()].join('/')))continue;
 const sub={E:e,H,A,ds,m15:H<27?272:H<30?273:275,nextF:372,exact:X};sub.b=Math.min(...roots(sub,initial()).L.flat().map(y=>y.b));flat.set([e,H,A,ds.join('')].join('/'),sub);}}
assert.equal(flat.size,91);for(const {r,z}of D.bad){const key=[r.E,r.H,r.A,r.ds.join('')].join('/'),sub=flat.get(key);assert(sub);assert.deepEqual({...sub,exact:null},{...r,exact:null});assert(validProfileCut({r,z},sub));flat.delete(key);}assert.equal(flat.size,0);console.log("all 91 potential sixteen-point exceptions excluded");
