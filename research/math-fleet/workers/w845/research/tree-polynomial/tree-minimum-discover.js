"use strict";
const fs=require('node:fs');
const {gridTreeStates}=require('./tree-polynomial-search.js');
function mod4Cache(K,cut=K-45){
 const D=Math.min(K-45,cut),u=new Uint8Array(D+1);u[0]=1;for(let w=1;w<=9;w++)for(let n=w;n<=D;n++)u[n]=(u[n]+u[n-w])&3;
 const bits=(fn)=>BigInt('0b'+Array.from(u,fn).reverse().join('')),P=bits(x=>x&1),even=bits(x=>1-(x&1)),two=bits(x=>x>>1)&even,mask=(1n<<BigInt(D+1))-1n;
 const acc=new Map,types=new Map;
 function invert(x,s){for(let d=s;d<=D;d*=2)x=(x^(x<<BigInt(d)))&mask;return x;}
 function correction(L){let c=acc.get(L);if(c===undefined){c=(invert(P,L)^P)&even;acc.set(L,c);}return c;}
 function columns(w,l){const id=w+':'+l;let cols=types.get(id);if(!cols){const q=invert((P^(P<<BigInt(w)))&mask,w*l);cols=[];for(let j=1;j<l&&j*w<=D;j++)cols.push((q<<BigInt(j*w))&even);types.set(id,cols);}return cols;}
 return{D,even,P,two,mask,correction,columns};}
function mod4NodePlan(t){
 const gcd=(a,b)=>{while(b){let r=a%b;a=b;b=r;}return a;},L=[],B=[];function rec(node){if(typeof node==='number')return node;let a=rec(node[0]),b=rec(node[1]),l=a/gcd(a,b)*b;L.push(l);if(l>a)B.push([a,l/a]);if(l>b)B.push([b,l/b]);return 2*l;}const K=rec(t);return{K,L,B};}
function mod4Tree(t,c,verifier=false){const plan=mod4NodePlan(t),base=new Map,types=new Set;let rhs=c.two,cols=0,reductions=0;
 for(let L of plan.L)rhs^=c.correction(L);const orig=rhs;
 function reduce(x,insert){while(x){let bit=x&(-x),u=base.get(bit);if(u===undefined){if(insert)base.set(bit,x);break;}x^=u;reductions++;}return x;}
 for(let [w,l] of plan.B){let k=w+':'+l;if(types.has(k))continue;types.add(k);let cp=c.columns(w,l);cols+=cp.length;for(let x of cp)reduce(x,true);}
 let rem=reduce(rhs,false),ok=rem===0n;return{ok,rank:base.size,cols,reductions,rawRHS:verifier?orig:null,rem:verifier?rem:null,basis:verifier?base:null};}
function firstBit(x){const z=(x&(-x)).toString(16);return 4*(z.length-1)+({1:0,2:1,4:2,8:3})[z[0]];}
function mod4Early(t,c){
 const plan=mod4NodePlan(t),B=[],types=new Set,base=new Map;let rhs=c.two,actual=0,reductions=0;for(let l of plan.L)rhs^=c.correction(l);
 for(let [w,l] of plan.B){let k=w+':'+l;if(types.has(k))continue;types.add(k);B.push([w,l,c.columns(w,l)]);}function push(x){while(x){let k=x&-x,b=base.get(k);if(b===undefined){base.set(k,x);break;}x^=b;reductions++;}}
 let begin=1;while(rhs){let target=firstBit(rhs);if(target<begin)return{ok:false,obstruction:target,cols:actual,rank:base.size,reductions};
 for(let d=begin;d<=target;d++)for(let [w,n,cols] of B)if(d%w===0&&d/w<n){push(cols[d/w-1]);actual++;}
 begin=target+1;while(rhs){let b=base.get(rhs&-rhs);if(b===undefined)break;rhs^=b;reductions++;}}
 return{ok:true,obstruction:null,rank:base.size,cols:actual,reductions};
}

function parityBig(x){let y=x.toString(16),v=0;for(let i=0;i<y.length;i++){const c=y.charCodeAt(i);v^=c<58?c-48:c-87;}return (0x6996>>>v)&1;}
function dualCertificate(t,c){
 let p=mod4Tree(t,c,true);if(p.ok)return null;const k=firstBit(p.rem),stop=1n<<BigInt(k);let y=stop;
 const b=[...p.basis].filter(([bit])=>bit<stop).sort((x,z)=>x[0]<z[0]?1:-1);for(let [bit,v]of b)if(parityBig(v&y))y|=bit;
 if(parityBig(p.rawRHS&y)!==1)throw Error('dual parity');return y;
}

function makeCatalogue(){const K=10080,all=gridTreeStates(K,K).all.map(x=>x.tree),fail=new Int32Array(all.length),ledger=[];let active=all.map((_,i)=>i);for(const h of [64,144,320,700,1500,3200,6400,10035]){let c=mod4Cache(K,h),next=[];for(const i of active){const r=mod4Early(all[i],c);if(r.ok)next.push(i);else fail[i]=r.obstruction;}ledger.push([h,active.length-next.length,next.length]);active=next;if(!active.length)break;}if(active.length)throw Error('survivor count '+active.length);let table=new Map,pairs=[],cache=new Map;for(let i=0;i<all.length;i++){const h=fail[i];let c=cache.get(h);if(!c){c=mod4Cache(K,h);if(h<700&&cache.size<300)cache.set(h,c);}const x=dualCertificate(all[i],c);if(x===null)throw Error('missing contradiction');const s=x.toString(16),p=mod4NodePlan(all[i]),key=p.B.sort((a,b)=>a[0]-b[0]||a[1]-b[1]).map(z=>z.join('x')).join('/');if(!table.has(s))table.set(s,table.size);pairs.push([key,table.get(s)]);}pairs.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);return{ledger,data:{period:K,ordering:'lexicographically sorted weightxlength/… profiles with each pair numerically sorted by weight then length',dual_hex:[...table.keys()],profile_dual_id:pairs.map(v=>v[1])}};}
if(require.main===module){const x=makeCatalogue();fs.writeFileSync(process.argv[2]||'tree-minimum-duals.json',JSON.stringify(x.data)+'\n');console.log(JSON.stringify({eliminatedThenRemaining:x.ledger,distinctCertificates:x.data.dual_hex.length}));}
module.exports={makeCatalogue};
