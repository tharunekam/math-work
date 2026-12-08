'use strict';
const {bank,pg,pl,pd,mon,modp,inv,pow,rootCut,gg}=require('./six-higher-eight-pin-curve-sieve.js');
const {directFive,canonical,chords}=require('./five-circular-high-direct-tori.js');
function canonicalTriple(){const z={d:3,h:1,P:[[0,0,0,0],[1,0,0,0],[0,1,0,0],[1,1,0,0],[0,0,1,0]]};z.H=chords(z);const tbl=directFive(8).terminal.filter(q=>q.d===3&&q.H.length===8);if(tbl.length!==1||canonical(z).key!==canonical(tbl[0]).key)throw Error('host identity');return z;}
const bez=(a,b)=>!b?[Math.sign(a),0]:(()=>{const [x,y]=bez(b,a%b);return [y,x-Math.trunc(a/b)*y];})(),dot=(x,y)=>x.reduce((n,c,i)=>n+c*y[i],0);
function baseChange(v){const M=[[1,0,0],[0,1,0],[0,0,1]],k=v.findIndex(t=>t);[M[0],M[k]]=[M[k],M[0]];
 for(let j=1;j<3;j++){const a=dot(M[0],v),b=dot(M[j],v);if(!b)continue;const g=gg(a,b),[x,y]=bez(a,b),p=M[0],q=M[j];M[0]=p.map((t,i)=>t*x+q[i]*y);M[j]=q.map((t,i)=>(a*t-b*p[i])/g);}if(dot(M[0],v)<0)M[0]=M[0].map(x=>-x);if(dot(M[0],v)!==1||dot(M[1],v)||dot(M[2],v))throw Error('torsion basis');return M;}
function threeBank(chart){if(chart.d!==3||chart.h!==1||chart.H.length!==8)throw Error('wrong three-dimensional host');const H=chart.H.map(q=>q.slice(0,3));
 const build=b=>bank({h:1,H:H.map(([a,c,d])=>[a,c+b*d,0])}).G.map(q=>q.map(f=>f.map(([a,t,j,k])=>{const d=Math.round(t/b),c=t-d*b;if(Math.abs(c)>3||Math.abs(d)>3||Math.abs(a)>3||j!==0)throw Error('Heron degree bound');return [a,c,d,k];}).sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2])));const G=build(8);if(JSON.stringify(G)!==JSON.stringify(build(9)))throw Error('three-variable monomial identity');
 const pairs=new Map();function add(t){const g=t.reduce(gg,0);if(!g)return;const s=t.find(v=>v)>0?1:-1;const v=t.map(x=>x*s/g),M=baseChange(v);if(g>2)throw Error('nonrational forbidden translate');for(const sign of (g===2?[1,-1]:[1]))pairs.set([v,sign].join(),{v,M,sign});}
 for(let j=0;j<H.length;j++){add(H[j]);for(let i=0;i<j;i++)for(const s of [1,-1])add(H[j].map((v,k)=>v+s*H[i][k]));}return {G,pairs:[...pairs.values()]};}
function threeMultiplicity(F,c){const groups=new Map();for(const t of F){const [a,b,d]=c.M.map(p=>dot(p,t.slice(0,3))),key=b+','+d;if(!groups.has(key))groups.set(key,[]);groups.get(key).push([BigInt(a),BigInt(t[3]*((c.sign===-1&&a%2)?-1:1))]);}
 for(let n=0;n<40;n++)if([...groups.values()].some(group=>group.reduce((s,[e,v])=>s+v*e**BigInt(n),0n)!==0n))return n;throw Error('unbounded multiplicity');}
function slice(F,axis,at){if(!F.length)return [];const lo=Math.min(...F.map(q=>q[axis])),hi=Math.max(...F.map(q=>q[axis])),p=Array(hi-lo+1).fill(0);for(const t of F){let c=t[3];for(let j=0;j<3;j++)if(j!==axis)c=modp(c*pow(at[j],t[j]));p[t[axis]-lo]=modp(p[t[axis]-lo]+c);}if(!p[0]||!p.at(-1))throw Error('bad seed degree');return p;}
function threeDirection(chart,axis,at){const {G,pairs}=threeBank(chart),S=G.map(q=>q.map(F=>slice(F,axis,at)));let seeds=0,removed=0,cuts=0;const residual=[];
 for(const a of [0,1])for(const [i,F] of G[a].entries()){if(!F.length)throw Error('generic Heron seed');seeds++;let p=S[a][i];for(const c of pairs){const v=c.v[axis];if(!v)continue;let h=c.sign;for(let j=0;j<3;j++)if(j!==axis)h=modp(h*pow(at[j],-c.v[j]));h=modp(h);const d=Array(1+Math.abs(v)).fill(0);d[0]=modp(-(v>0?h:inv[h]));d[d.length-1]=1;if(pg(p,d).length<2)continue;const k=threeMultiplicity(F,c);for(let z=0;z<k;z++){const [Q,r]=pd(p,d);if(r.length)throw Error('inexact global divisor');p=Q;removed++;}}
 let all=mon(p),one=mon(p);for(let j=0;j<8&&one.length>1;j++)if(a!==j){const A=rootCut(all,S[j]),B=rootCut(one,S[j]);one=pl(B,all);all=A;cuts++;}if(one.length>1)residual.push({a,i,degree:one.length-1});}
 return {axis,at,seeds,removed,cuts,residual};}
module.exports={canonicalTriple,threeBank,threeDirection};
if(require.main===module){const family=canonicalTriple();for(let j=0;j<3;j++)console.log(JSON.stringify(threeDirection(family,j,[37,41,59])));}
