'use strict';
function terminalWordPolynomials(n,cap,terminal,includeExterior=true){
 if(n<3||n>9000||cap<0)throw Error('unsupported level/radius');
 const m=x=>(x%n+n)%n,k4=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
 function norm4(a,b,c,d){
   const ap=m(-a),bp=m(-b),cp=m(-c),dp=m(-d);
   return a<ap||(a===ap&&(b<bp||(b===bp&&(c<cp||(c===cp&&d<=dp)))))?k4(a,b,c,d):k4(ap,bp,cp,dp);
 }
 const phi=(1+Math.sqrt(5))/2,half=Math.ceil(cap/2),rad=half;
 // The integral shortlex growth is Fibonacci, but finite group order is also an upper bound.
 // Grow coordinate storage only when reached.
 const bound=Math.min(n**3,Math.ceil(10*phi**(rad+1))+32);
 let size=32;while(size<bound*1.65)size*=2;
 if(size>2**26)throw Error('resource bound exceeds configured table');
 const keys=new Float64Array(size),depth=new Uint8Array(size),mask=size-1;
 function ix(k,table,mask){let h=(k>>>0)^Math.imul(Math.floor(k/4294967296),0x9e3779b1);
   h=Math.imul(h^(h>>>16),0x7feb352d);h=Math.imul(h^(h>>>15),0x846ca68b);h=(h^(h>>>16))&mask;
   const want=k+1;while(table[h]!==0&&table[h]!==want)h=(h+1)&mask;return h;}
 let space=Math.min(1024,bound),A=new Uint16Array(4*space),D=new Uint8Array(space),count=0;
 function add(a,b,c,d,h){
   const k=norm4(a,b,c,d),i=ix(k,keys,mask);if(keys[i])return;
   keys[i]=k+1;depth[i]=h;if(count===space){space=Math.min(bound,2*space);if(space===count)throw Error('state bound');const a2=new Uint16Array(4*space),d2=new Uint8Array(space);a2.set(A);d2.set(D);A=a2;D=d2;}
   A[4*count]=a;A[4*count+1]=b;A[4*count+2]=c;A[4*count+3]=d;D[count++]=h;
 }
 add(1,0,0,1,0);
 for(let i=0;i<count&&D[i]<rad;++i){const a=A[4*i],b=A[4*i+1],c=A[4*i+2],d=A[4*i+3],h=D[i]+1;
   add(b,m(-a),d,m(-c),h);add(a,m(a+b),c,m(c+d),h);add(a,m(b-a),c,m(d-c),h);
 }

 function dist(g){const k=norm4(...g),i=ix(k,keys,mask);return keys[i]?depth[i]:-1;}
 const memo=new Map([[norm4(1,0,0,1),[1n]]]);
 function poly(g){
   const key=norm4(...g);if(memo.has(key))return memo.get(key);
   const [a,b,c,d]=g,h=dist(g),out=Array(h+1).fill(0n);
   for(const [z,t] of [[[b,m(-a),d,m(-c)],1],[[a,m(b+a),c,m(d+c)],0],[[a,m(b-a),c,m(d-c)],0]]){
     if(dist(z)!==h-1)continue;const v=poly(z);for(let k=0;k<v.length;k++)out[k+t]+=v[k];
   }
   while(out.length>1&&!out.at(-1))out.pop();memo.set(key,out);return out;
 }
 const records=new Map(),fullIds=new Set(terminal.map(t=>k4(...t)));
 function take(g,h){
   const key=norm4(...g),prior=records.get(key);if(prior){if(prior.h!==h)throw Error('rank assignment');return;}
   records.set(key,{g,h});
 }
 for(const g of terminal){take(g,cap);if(!includeExterior)continue;const [a,b,c,d]=g;
   for(const z of [[b,m(-a),d,m(-c)],[m(-b),a,m(-d),c],[a,m(a+b),c,m(c+d)],[a,m(b-a),c,m(d-c)],
     [m(-c),m(-d),a,b],[c,d,m(-a),m(-b)],[m(a+c),m(b+d),c,d],[m(a-c),m(b-d),c,d]])take(z,fullIds.has(k4(...z))?cap:cap-1);}
 const items=[];
 for(const {g,h} of records.values()){const [u,v,w,z]=g, cutoff=Math.floor(h/2);let witnesses=0,cheaper=false;
   const f=Array(h+1).fill(0n);
   for(let i=0;i<count;++i){if(D[i]>cutoff)break;const a=A[4*i],b=A[4*i+1],c=A[4*i+2],d=A[4*i+3];
     const X=[m(u*a+v*c),m(u*b+v*d),m(w*a+z*c),m(w*b+z*d)],r=dist(X);if(r<0)continue;
     if(r+D[i]<h){cheaper=true;continue;}if(r+D[i]!==h||D[i]!==cutoff)continue;
     ++witnesses;const P=poly(X),Q=poly([a,b,c,d]);for(let j=0;j<P.length;j++)for(let k=0;k<Q.length;k++)f[j+k]+=P[j]*Q[k];
   }
   if(cheaper||!witnesses||f[0])throw Error('incorrect nontranslation true rank '+g);
   const proj=f.reduce((s,v)=>s+v,0n),weighted=f.reduce((s,v,i)=>s+(v<<BigInt(i)),0n);
   if(weighted%2n)throw Error('central sign multiplicity');
   items.push({g,h,midpointVertices:witnesses,projectiveGeodesics:proj.toString(),literalGeodesicsToOneSign:(weighted/2n).toString(),rotationHistogram:f.map((v,i)=>[i,v.toString()]).filter(([i,v])=>v!=='0')});
 }
 return {n,cap,positiveHalfStates:count,recursiveHalfStates:memo.size,projectiveTargets:items};
}
module.exports={terminalWordPolynomials};
