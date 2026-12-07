function rotationDistances(n,cap,completeCheck=false){
 if(n<3||n>9000||cap<0)throw Error('unsupported level/radius');
 const m=x=>(x%n+n)%n,k4=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
 function norm4(a,b,c,d){
   const ap=m(-a),bp=m(-b),cp=m(-c),dp=m(-d);
   return a<ap||(a===ap&&(b<bp||(b===bp&&(c<cp||(c===cp&&d<=dp)))))?k4(a,b,c,d):k4(ap,bp,cp,dp);
 }
 const phi=(1+Math.sqrt(5))/2,half=Math.ceil(cap/2),rad=completeCheck?cap:half;
 // The integral shortlex growth is Fibonacci, but finite group order is also an upper bound.
 // Grow coordinate storage only when reached.
 const bound=Math.min(n**3,Math.ceil(10*phi**(rad+1))+32);
 let size=32;while(size<bound*1.65)size*=2;
 if(size>2**26)throw Error('resource bound exceeds configured table');
 const keys=new Float64Array(size),mask=size-1;
 function ix(k,table,mask){let h=(k>>>0)^Math.imul(Math.floor(k/4294967296),0x9e3779b1);
   h=Math.imul(h^(h>>>16),0x7feb352d);h=Math.imul(h^(h>>>15),0x846ca68b);h=(h^(h>>>16))&mask;
   const want=k+1;while(table[h]!==0&&table[h]!==want)h=(h+1)&mask;return h;}
 let space=Math.min(1024,bound),A=new Uint16Array(4*space),D=new Uint8Array(space),count=0;
 function add(a,b,c,d,h){
   const k=norm4(a,b,c,d),i=ix(k,keys,mask);if(keys[i])return;
   keys[i]=k+1;if(count===space){space=Math.min(bound,2*space);if(space===count)throw Error('state bound');const a2=new Uint16Array(4*space),d2=new Uint8Array(space);a2.set(A);d2.set(D);A=a2;D=d2;}
   A[4*count]=a;A[4*count+1]=b;A[4*count+2]=c;A[4*count+3]=d;D[count++]=h;
 }
 add(1,0,0,1,0);
 for(let i=0;i<count&&D[i]<rad;++i){const a=A[4*i],b=A[4*i+1],c=A[4*i+2],d=A[4*i+3],h=D[i]+1;
   add(b,m(-a),d,m(-c),h);add(a,m(a+b),c,m(c+d),h);add(a,m(b-a),c,m(d-c),h);
 }
 const tor=new Map(),anti=new Map();
 function put(a,b,c,d,h){
   const where=a===d&&b===m(-c)?tor:a===m(-d)&&b===c?anti:null;
   if(!where)throw Error('bad Gram join');
   const k=norm4(a,b,c,d);if(!where.has(k)||where.get(k)>h)where.set(k,h);
 }
 let joined=0;
 if(completeCheck){
   for(let i=0;i<count;i++){const a=A[4*i],b=A[4*i+1],c=A[4*i+2],d=A[4*i+3];if((a===d&&b===m(-c))||(a===m(-d)&&b===c))put(a,b,c,d,D[i]);}
 }else{
   let gs=32;while(gs<Math.min(2*n*n,2*count))gs*=2;
   const gkeys=new Float64Array(gs),heads=new Int32Array(gs),links=new Int32Array(count);
   for(let i=0;i<count;++i){
     const a=A[4*i],b=A[4*i+1],c=A[4*i+2],d=A[4*i+3],h=D[i];
     const u=m(a*a+c*c),v=m(a*b+c*d),w=m(b*b+d*d),g=Math.min((u*n+v)*n+w,(m(-u)*n+m(-v))*n+m(-w));
     const pos=ix(g,gkeys,gs-1);gkeys[pos]=g+1;
     for(let j=heads[pos]-1;j>=0&&D[j]+1>=h;j=links[j]-1){
       if(h+D[j]>cap)continue;
       ++joined;const e=A[4*j],f=A[4*j+1],r=A[4*j+2],s=A[4*j+3];
       const aa=m(a*s-b*r),bb=m(b*e-a*f),cc=m(c*s-d*r),dd=m(d*e-c*f);
       put(aa,bb,cc,dd,h+D[j]);put(dd,m(-bb),m(-cc),aa,h+D[j]);
     }
     links[i]=heads[pos];heads[pos]=i+1;
   }
   put(1,0,0,1,0);
 }
 function output(group){
   const hist=Array(cap+1).fill(0),missing=[],extreme=[];let total=0;
   for(let a=0;a<n;++a)for(let b=0;b<n;++b){
     const e=(a*a+b*b)%n,wanted=group===tor?1:n-1;if(e!==wanted)continue;
     ++total;const c=group===tor?m(-b):b,d=group===tor?a:m(-a),key=norm4(a,b,c,d);
     const h=a===n-1&&b===0&&group===tor?2:group.get(key);
     if(h===undefined||h>cap)missing.push([a,b]);else ++hist[h];
   }
   let max=cap;while(max>0&&!hist[max])--max;
   for(let a=0;a<n;++a)for(let b=0;b<n;++b){
      const e=(a*a+b*b)%n,wanted=group===tor?1:n-1;if(e!==wanted)continue;
      const c=group===tor?m(-b):b,d=group===tor?a:m(-a),key=norm4(a,b,c,d),h=a===n-1&&b===0&&group===tor?2:group.get(key);
      if(h===max)extreme.push([a,b]);
   }
   return {population:total,signedHistogram:hist,aboveCap:missing,lastAttained:max,lastVertices:extreme};
 }
 return {n,cap,states:count,joinedPairs:joined,commuting:output(tor),anticommuting:output(anti)};
}

if(require.main===module)console.log(JSON.stringify(rotationDistances(Number(process.argv[2]),Number(process.argv[3]),process.argv[4]==='direct')));
module.exports={rotationDistances};
