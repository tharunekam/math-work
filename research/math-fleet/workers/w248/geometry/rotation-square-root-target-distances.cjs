function rotationRoots(n,cap){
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

 const rows=[];
 for(let u=1;2*u<n;++u){if((2*u*u-1)%n)continue;let best=cap+1,layers=Array(cap+1).fill(0);
   for(let i=0;i<count;++i){const a=A[4*i],b=A[4*i+1],c=A[4*i+2],d=A[4*i+3];
    const k=norm4(m(u*(a-c)),m(u*(b-d)),m(u*(a+c)),m(u*(b+d))),pos=ix(k,keys,mask);
    if(!keys[pos])continue;const h=D[i]+depth[pos];if(h<=cap&&Math.abs(D[i]-depth[pos])<=1){best=Math.min(best,h);layers[h]++;}
   }
   rows.push({positiveResidue:u,distance:best>cap?null:best,balancedSplitsAtMinimum:best>cap?0:layers[best]});
 }
 return {n,cap,projectiveHalfBall:count,rows};
}
if(require.main===module)console.log(JSON.stringify(rotationRoots(Number(process.argv[2]),Number(process.argv[3]))));
module.exports={rotationRoots};
