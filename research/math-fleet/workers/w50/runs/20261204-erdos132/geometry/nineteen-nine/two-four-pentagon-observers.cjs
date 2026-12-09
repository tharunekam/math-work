'use strict';
const {circleField}=require('../verify_eight_seven_chords.js');
function run(){
 const R=circleField(5),{one,root,plus,minus,times,shift,constPoly,gcd,without,pack}=R;
 const K=constPoly,t=shift([one],1),phi=plus([one],plus([root(1)],[root(-1)])),C=plus(K(2),phi),P=times(phi,phi),H=minus(P,t),neg=x=>minus([],x),sq=x=>times(x,x);
 const upper=[[[],K(1)],[H,times(phi,t)],[C,phi],[plus(H,times(C,t)),t]],pins=upper.concat(upper.slice().reverse().map(([x,y])=>[x,neg(y)]));
 const dist=(p,q)=>plus(sq(minus(p[0],q[0])),times(C,sq(minus(p[1],q[1]))));
 const word='1247542136764145753467134121',labels=[];let e=0;
 for(let i=0;i<8;i++)for(let j=i+1;j<8;j++,e++){const k=Number(word[e])-1,d=dist(pins[i],pins[j]);
  if(labels[k]&&minus(d,labels[k]).length)throw Error('rank mismatch');labels[k]=d;}
 const palette=labels.slice(0,6),den=times(K(4),C),den2=sq(den),base=plus(sq(C),times(C,minus(P,K(1))));
 const avoid=[t,minus(t,K(1)),minus(t,phi)];
 for(let i=0;i<7;i++)for(let j=0;j<i;j++)avoid.push(minus(labels[i],labels[j]));
 const clean=f=>{if(!f.length)return f;for(const b of avoid)if(f.length>1)f=without(f,b);return f;};
 const words=[],generic=[];
 for(let a=0;a<6;a++)for(let b=0;b<6;b++)for(let c=0;c<6;c++){
  const [d0,d7,d2]=[palette[a],palette[b],palette[c]],v=minus(d7,d0),h=minus(times(K(2),plus(base,minus(d0,d2))),times(minus(phi,K(1)),v));
  const D=p=>plus(sq(minus(h,times(den,p[0]))),times(C,sq(minus(v,times(den,p[1])))));
  let f=clean(minus(D(pins[0]),times(den2,d0)));
  for(const i of [1,3,4,5,6]){
   if(f.length===1)break;const z=D(pins[i]),r=palette.map(l=>minus(z,times(den2,l)));
   if(!r.some(q=>!q.length))f=clean(gcd(f,r.reduce(times,[one])));
  }
  if(f.length===1)continue;if(!f.length)generic.push([a,b,c]);else words.push({s:[a,b,c],p:pack(f)});
 }
 return {word,generic,finite:words};
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run()));
