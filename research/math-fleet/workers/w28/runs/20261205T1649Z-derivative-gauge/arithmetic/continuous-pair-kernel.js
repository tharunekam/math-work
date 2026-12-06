'use strict';
const {Q,add,sub,mul,div,scale,sq,logBounds,enclose}=require('./sub-square-root-pair-kernel').rational;
const zero=Q(0),one=Q(1),half=Q(1,2);
function check(x){if(!x)throw Error('rational endpoint');}
function interval(q){return [q,q];}
function plus(a,b){return a.map((q,i)=>add(q,b[i]));}
function times(c,a){return c[0]<0n?[mul(c,a[1]),mul(c,a[0])]:a.map(q=>mul(c,q));}
function integral(s,t,constant,linear,inverse){
 const width=sub(t,s),area=scale(sub(sq(t),sq(s)),1,2);
 return plus(interval(add(mul(constant,width),mul(linear,area))),times(inverse,logBounds(div(t,s))));
}
function wedge(s,t,A,B){
 // Integrate v from s to t and u from A+Bv to 1/2, with density 1/v.
 const b=half;
 return {
  probability:integral(s,t,sub(zero,B),zero,sub(b,A)),
  gain:integral(s,t,sub(add(sub(b,A),B),scale(mul(A,B),2)),sub(sub(zero,B),sq(B)),sub(add(sub(sq(b),b),A),sq(A))),
  restart:integral(s,t,sub(zero,mul(A,B)),scale(sq(B),-1,2),scale(sub(sq(b),sq(A)),1,2))
 };
}
function upperPair(s,t){
 return {gain:integral(s,t,Q(-3,2),Q(2),Q(1,4)),restart:integral(s,t,zero,half,Q(-1,8))};
}
function run(){
 const a=Q(30,43),s=Q(6,11),v=Q(688,1073),freeze=Q(273,425),k=Q(40,59),c=Q(15,28),j=Q(20,39),gamma=Q(9,100);
 const firstFloor=x=>sub(Q(4,5),scale(x,11,20));
 check(sub(firstFloor(s),half)[0]===0n&&sub(firstFloor(v),mul(a,v))[0]===0n);
 check(sub(v,s)[0]>0n&&sub(freeze,v)[0]>0n&&sub(k,freeze)[0]>0n&&sub(a,k)[0]>0n&&sub(half,sq(a))[0]>0n);
 const theta=sub(Q(2),div(one,freeze));check(sub(theta,Q(121,273))[0]===0n);
 const mu=scale(sub(Q(11),scale(theta,6)),1,10);
 check(sub(scale(mul(a,freeze),2),sub(one,mul(freeze,sub(one,mu))))[0]>0n);
 const wedges=[wedge(s,v,Q(4,5),Q(-11,20)),wedge(v,a,zero,a)],pair=upperPair(c,a),jia=upperPair(j,c);
 let G=plus(interval(mul(a,sub(one,a))),plus(pair.gain,times(Q(1,200),jia.gain)));
 let R=plus(interval(scale(sub(one,sq(a)),1,2)),plus(pair.restart,times(Q(1,200),jia.restart)));
 let mass=interval(zero);
 for(const w of wedges){G=plus(G,w.gain);R=plus(R,w.restart);mass=plus(mass,w.probability);}
 const cutoffGain=times(gamma,integral(k,a,sub(zero,a),mul(a,add(one,a)),zero));
 const cutoffRestart=times(gamma,integral(k,a,zero,scale(add(one,sq(a)),1,2),zero));
 G=plus(G,cutoffGain);R=plus(R,cutoffRestart);
 const supremum=add(R[1],scale(mul(gamma,sub(sq(a),sq(k))),1,2));
 check(sub(Q(3,10),supremum)[0]>0n);
 const q=[div(G[0],sub(one,R[0])),div(G[1],sub(one,R[1]))];
 const fmt=x=>[enclose(x[0],true),enclose(x[1],false)];
 return {unit:'1000000000000000',exactSubHalfProbability:fmt(mass),reward:fmt(G),restart:fmt(R),entropy:fmt(q),denominator:fmt(plus(interval(one),q)),operatorNormUpper:enclose(supremum,false),originalRootVerdict:null};
}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(),null,2));
