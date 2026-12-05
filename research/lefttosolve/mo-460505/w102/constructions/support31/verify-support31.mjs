// Independent exact integer replay; no optimizer. Node >=18.
import {readFileSync} from 'node:fs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const check=(p,m)=>{if(!p)throw Error(m||'verification failure')};
const sum=a=>a.reduce((s,t)=>s+t,0), bn=x=>BigInt(x);
function choose(n,k){if(k<0||k>n)return 0n;let r=1n;for(let i=1;i<=k;i++)r=r*bn(n-i+1)/bn(i);return r;}
const dot=(a,b)=>{check(a.length===b.length,'dimension');return a.reduce((s,t,i)=>s+bn(t)*bn(b[i]),0n)};
const key=h=>h.join(',');
const hists=new Map();
function hist(w,n,s,b,h){if(w===13){if(!n&&!s)hists.set(key(h),h);return;}
 let cst=Math.max(0,26-9*w)+Math.max(0,6*w-27);for(let c=0;c<=Math.min(n,Math.floor(s/w));c++){if(c*cst>b)break;const nn=n-c,ss=s-w*c;if(ss<nn*(w+1)||ss>12*nn)continue;hist(w+1,nn,ss,b-c*cst,[...h,c]);}}
hist(1,30,108,54,[]);check(hists.size===588,'histograms');
function* counts(s,k,p=[]){if(s.length===0){if(k===0)yield p;return}for(let i=0;i<=Math.min(k,s[0]);i++)yield* counts(s.slice(1),k-i,[...p,i]);}
function* all(s,p=[]){if(!s.length){yield p;return}for(let i=0;i<=s[0];i++)yield* all(s.slice(1),[...p,i]);}
const pairs=n=>Array.from({length:n},(_,i)=>Array.from({length:n-i},(_,j)=>[i,i+j])).flat();
const pc=t=>pairs(t.length).map(([i,j])=>i===j?choose(t[i],2):bn(t[i]*t[j]));
const pick=(s,t)=>t.reduce((r,v,i)=>r*choose(s[i],v),1n);
const eq=(a,b)=>key(a)===key(b);
function info(h){let w=[0],s=[82];for(let i=0;i<12;i++)if(h[i]){w.push(i+1);s.push(h[i]);}return [w,s]}
// Analytic missing-pair and two-zero-pair bound, with type-specific overlap.
let analytic=0;
for(const [id,h] of [...hists]){let lo=0,hi=0,l=0,g=0;for(let i=0;i<12;i++){const w=i+1;if(w<=2){l+=h[i];lo+=h[i]*(26-9*w)}if(w>=5){g+=h[i];hi+=h[i]*(6*w-27)}}
 let m=Math.max(Math.ceil(lo/2),lo-Number(choose(l,2))),q=Math.max(Math.ceil(hi/2),hi-Number(choose(g,2)));if(m+q>27){hists.delete(id);analytic++;}}
check(analytic===461&&hists.size===127,'analytic');
let hostCols=0;const H=read('support30-host-first-certificates.json');
for(const r of H.certificates){check(hists.delete(key(r.hist)),'duplicate or invalid host histogram');const [w,s]=info(r.hist),k=w.length,v=r.coeff;check(v.slice(k).every(x=>x>=0),'host sign');let rhs=[...s.map((n,i)=>n*(1+3*w[i])),...pc(s)];check(dot(v,rhs)===bn(r.sum)&&r.sum<0,'host RHS');for(const t of counts(s,4)){check(dot(v,[...t,...pc(t)])>=0n,'host column');hostCols++;}}
check(H.certificates.length===122&&hists.size===5,'host coverage');
let J=read('support30-joint-108-certificates.json');const outs=[];
function lex(a,b){for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0}
const expand=t=>t.flatMap((n,i)=>Array(n).fill(i));
for(const r of J){check(hists.delete(key(r.hist)),'joint histogram');const [w,s]=info(r.hist),W=w.slice(1),S=s.slice(1),n=S.length;
 const terms=[...all(Array(n).fill(3))].filter(t=>sum(t)<=3),fourth=[...counts(Array(n).fill(4),4)].filter(t=>pick(S,t)>0n).sort((a,b)=>lex(expand(a),expand(b)));
 const L=fourth.map(t=>pairs(n).map(([i,j])=>{let beta=t.map((a,k)=>a-(k===i)-(k===j));if(beta.some(x=>x<0))return 0;return Math.min(...beta.flatMap((b,k)=>b?[Math.floor((S[k]-(k===i)-(k===j))/b)]:[]))}));
 let rhs=[...terms.map(t=>pick(S,t)*(3n**bn(7-sum(t))-1n)/2n),...s.map((a,i)=>a*(1+3*w[i])),...pc(s)];
 const E=terms.length+s.length;check(E===r.equalities,'equality length');for(let i=0;i<fourth.length;i++){const B=pick(S,fourth[i]);rhs.push(-13n*B,39n*B+27n*dot(L[i],pc(S)));}rhs.push(39n*choose(30,4)+27n*14n*choose(30,2));
 const v=r.coeff;check(v.slice(E).every(x=>x>=0)&&v.length===rhs.length&&v.length-E===r.inequalities,'joint sign');check(dot(v,rhs)===bn(r.sum)&&r.sum<0,'joint RHS');let nx=0,ny=0;
 for(const x of all(S)){const z=dot(x,W);if(z<24n||z>108n||z%3n!==0n)continue;let col=[...terms.map(t=>pick(x,t)),...Array(s.length+pc(s).length).fill(0)];for(const t of fourth){let a=pick(x,t);col.push(-a,3n*a)}col.push(3n*choose(sum(x),4));check(dot(v,col)>=0n,'joint hyperplane');nx++;}
 for(const c of counts(s,4)){let col=[...Array(terms.length).fill(0),...c,...pc(c)];for(let i=0;i<fourth.length;i++){let q=eq(c,[0,...fourth[i]])?1n:0n;col.push(27n*q,27n*(dot(L[i],pc(c.slice(1)))-3n*q));}col.push(27n*(14n*choose(4-c[0],2)-3n*bn(c[0]===0)));check(dot(v,col)>=0n,'joint host');ny++;}
 check(eq([nx,ny],r.columns),'joint column count');outs.push([r.hist,nx,ny,r.sum]);}
check(hists.size===0&&J.length===5,'joint coverage');
let coeff=[[-2160,0,0],[513,0,1],[620,1,0],[-36,0,2],[-123,1,1],[-120,2,0],[6,1,2],[15,2,1],[12,3,0]];
for(let a=0;a<=21;a+=3)for(let b=0;b<=8;b++)if(4*a+3*b>=24)check(coeff.reduce((s,[c,i,j])=>s+bn(c)*choose(a,i)*choose(b,j),0n)>=0n,'29 point polynomial');check(coeff.reduce((s,[c,i,j])=>s+bn(c)*choose(21,i)*choose(8,j)*(3n**bn(7-i-j)-1n)/2n,0n)===-11736n,'29 moment');
console.log(JSON.stringify({support29Moment:-11736,histograms:588,analytic,hostExcluded:H.certificates.length,hostCols,joint:outs,remaining:hists.size}));
