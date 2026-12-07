'use strict';
function embeddings(A,B,budget){
 const canon=v=>v.find(x=>x)<0?v.map(t=>-t):v,mul=([a,b,c,d],[e,f,g,h])=>canon([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]),iv=([a,b,c,d])=>[d,-b,-c,a],marks=[[1,0,0,1],[0,-1,1,0],[1,1,0,1],[1,-1,0,1]];
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),eq=(x,y)=>[-1,1].some(s=>{let c=0;for(let i=0;i<4;i++)c=gcd(c,x[i]-s*y[i]);return !c||c>=1025;});
 const N=[...new Map(B.flatMap(t=>marks.map(h=>mul(t,h))).map(x=>[x.join(),x])).values()];
 const C=[...new Map(A.slice(0,budget+1).flatMap(x=>N.map(y=>mul(y,iv(x)))).map(z=>[z.join(),z])).values()].filter(h=>A.filter(x=>!N.some(y=>eq(mul(h,x),y))).length<=budget);
 return C;
}
function quotientTrace(u,v){const [a,b,c,d]=u,[e,f,g,h]=v;return Math.abs(d*e-b*g-c*f+a*h);}
function crossPair(A,B,budget){
 const C=embeddings(A,B,budget);let possible=0,maxTrace=0;
 for(const u of C)for(const v of C){const t=quotientTrace(u,v);maxTrace=Math.max(maxTrace,t);if(t===1||t+1>=1025)possible++;}
 return {embeddings:C.length,compatible:possible,maxTrace};
}
function selfMarks(A,budget){
 const C=embeddings(A,A,budget),rot=C.some(v=>{let t=Math.abs(v[0]+v[3]);return t===0||t>=1025;}),
       trans=C.some(v=>{let t=Math.abs(v[0]+v[3]);return v.join()!=='1,0,0,1'&&(t===2||t+2>=1025);});
 return {rot,trans};
}

module.exports={embeddings,crossPair,selfMarks};
