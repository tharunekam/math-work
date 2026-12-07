'use strict';
function bruteCusp(j,h,delta,cap,H){
 if(j>4)throw Error('direct enumeration only through four');
 const M=([a,b,c,d],[e,f,g,k])=>{let A=[a*e+b*g,a*f+b*k,c*e+d*g,c*f+d*k];return A.find(x=>x)<0?A.map(x=>-x):A;};
 const I=[1,0,0,1],S=[0,1,-1,0],T=[1,1,0,1],V=[1,-1,0,1],fixed=h===2?[I,T]:[I],gen=[S,T,V],key=a=>a.join(','),star=x=>[x,...gen.map(a=>M(x,a))],shift=x=>[M(T,x),M(V,x)],set=xs=>new Set(xs.map(key)),rootForbidden=set([...fixed,...fixed.map(x=>M(x,S))]);
 const D=new Map([[key(I),0]]),rings=[[I]];for(let d=1;d<=3;d++){const next=[];for(const a of rings[d-1])for(const b of gen){const x=M(a,b);if(!D.has(key(x))){D.set(key(x),d);next.push(x);}}rings.push(next);}
 const legalCache=new Map();function legal(a){let k=key(a);if(legalCache.has(k))return legalCache.get(k);let yes=!rootForbidden.has(k);for(let u=-2;yes&&u<=2*j+3;u++){if(delta+u>0&&H(M([1,u,0,1],a)).projectiveHeight<delta+u)yes=false;}legalCache.set(k,yes);return yes;}
 function score(A){const footprint=A.flatMap(x=>[...star(x),...shift(x)]),any=set([...fixed.flatMap(star),...footprint]);const both=[...footprint,...fixed.map(x=>M(x,S)),T,...(h===2?[[1,2,0,1]]:delta===1?[I]:[])];return {weight:any.size+set(both).size,both};}
 let families=new Map([['',[]]]);for(let k=0;k<j;k++){const next=new Map();for(const A of families.values()){const present=set(A);for(const a of [...fixed,...A])for(const b of [...rings[1],...rings[2]]){const x=M(a,b);if(present.has(key(x))||!legal(x))continue;const B=[...A,x],id=B.map(key).sort().join('/');if(!next.has(id)&&score(B).weight<=cap)next.set(id,B);}}families=next;}
 let affordable=0,exposed=0;const scores={};for(const A of families.values()){const {weight,both}=score(A);if(weight>cap)continue;affordable++;const forbidden=set([...A.flatMap(x=>[...rings[0],...rings[1],...rings[2]].map(g=>M(x,g))),...both.flatMap(x=>[...star(x),...shift(x)])]);if(A.every(x=>rings[3].some(g=>!forbidden.has(key(M(x,g)))))){exposed++;scores[weight]=(scores[weight]||0)+1;}}
 return {affordable,exposed,scores};
}
module.exports={bruteCusp};
