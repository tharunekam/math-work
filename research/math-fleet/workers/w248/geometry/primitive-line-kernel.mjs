// Primitive-row join in the four original marked integral-projective charts.
function halfBall(radius,visit){
 if(radius<0)return;
 visit(1,0,0,1,0);if(radius>=1)visit(0,-1,1,0,1);
 function grow(a,b,c,d,x,y){
  if(x+1<=radius){const q=b+a,t=d+c;
   visit(a,q,c,t,x+1);if(x+2<=radius)visit(q,-a,t,-c,x+2);
   grow(a,q,c,t,x+1,x+2);}
  if(y+1<=radius){const p=a+b,s=c+d;
   if(y+2<=radius)visit(p,b,s,d,y+2);visit(b,-p,d,-s,y+1);
   grow(p,b,s,d,y+2,y+1);}
 }
 grow(1,0,0,1,0,1);grow(0,-1,1,0,1,0);
}
function halfSize(q){let k=0;halfBall(q,()=>k++);return k;}
function joinLine(n,L,R,cutoff){
 const ra=Math.floor(cutoff/2),rb=cutoff-ra,num=halfSize(ra),A=new Int32Array(num),B=new Int32Array(num),next=new Int32Array(num),len=new Uint8Array(num),head=new Int32Array(n*n);head.fill(-1);
 const tab=new Uint8Array(n).fill(255),mod=x=>{const y=x%n;return y<0?y+n:y;};
 const LInv=[L[3],-L[1],-L[2],L[0]];let count=0,pairs=0;
 function normalized(M,a,b,c,d,fn){
    let C=mod(M[2]*a+M[3]*c),D=mod(M[2]*b+M[3]*d),aa=mod(M[0]*a+M[1]*c),bb=mod(M[0]*b+M[1]*d);
    const cc=mod(-C),dd=mod(-D);if(cc<C||cc===C&&dd<D){C=cc;D=dd;aa=mod(-aa);bb=mod(-bb);}
    fn(C*n+D,aa,bb);
 }
 halfBall(ra,(a,b,c,d,h)=>normalized(LInv,a,b,c,d,(key,aa,bb)=>{
   A[count]=aa;B[count]=bb;len[count]=h;next[count]=head[key];head[key]=count++;
 }));
 halfBall(rb,(a,b,c,d,h)=>normalized(R,a,b,c,d,(key,aa,bb)=>{
   for(let i=head[key];i!==-1;i=next[i]){pairs++;
    const k=mod(B[i]*aa-A[i]*bb),sum=len[i]+h;
    if(sum<tab[k])tab[k]=sum;
   }
 }));
 return {tab:Array.from(tab,v=>v===255?cutoff+1:v),halfball:count,pairs,cutoff};
}

function cyclicCostJoin(n,limit,lhs,rhs,dense){
 const ans=Array(n).fill(limit+1);
 if(!dense){for(const [i,p] of lhs)for(const [j,q] of rhs){const k=(i-j+n)%n;if(p+q<ans[k])ans[k]=p+q;}return ans;}
 let w=1;while(16**w<=n)w++;const stride=2*n-1,z="0".repeat(w),one="0".repeat(w-1)+"1";
 function pack(arr,inv){let maxCost=0;for(const entry of arr)maxCost=Math.max(maxCost,entry[1]);const cells=Array(stride*maxCost+n).fill(z);for(const [i,p] of arr){const t=inv?(n-i)%n:i;cells[stride*p+t]=one;}return BigInt("0x"+cells.reverse().join(""));}
 if(!lhs.length||!rhs.length)return ans;
 const hex=(pack(lhs,false)*pack(rhs,true)).toString(16),m=hex.length;
 function has(k){const a=m-(k+1)*w,b=m-k*w;if(b<=0)return false;return parseInt(hex.slice(Math.max(0,a),b),16)>0;}
 for(let k=0;k<n;k++)for(let d=0;d<=limit;d++){const i=stride*d+k;if(has(i)||(k+n<stride&&has(i+n))){ans[k]=d;break;}}
 return ans;
}

function adaptiveLine(n,L,R,limit,policy="adaptive"){
 const a=Math.floor(limit/2),b=limit-a,mod=x=>((x%n)+n)%n,rows=new Map(),ans=Array(n).fill(limit+1);
 const inv=[L[3],-L[1],-L[2],L[0]];let totalDense=0,totalSparse=0,maxPairs=0,entries=0;
 function half(M,w,isLeft){
  halfBall(w,(a,b,c,d,cost)=>{
   let C=mod(M[2]*a+M[3]*c),D=mod(M[2]*b+M[3]*d),A=mod(M[0]*a+M[1]*c),B=mod(M[0]*b+M[1]*d);
   const cc=mod(-C),dd=mod(-D);if(cc<C||cc===C&&dd<D){C=cc;D=dd;A=mod(-A);B=mod(-B);}
   const key=C*n+D;let row=rows.get(key);if(!row){if(!isLeft)return;row={A,B,X:new Map,Y:new Map};rows.set(key,row);}
   const p=mod(B*row.A-A*row.B),side=isLeft?row.X:row.Y,h=side.get(p);if(h===undefined||h>cost)side.set(p,cost);
  });
 }
 half(inv,a,true);half(R,b,false);
 for(const {X,Y} of rows.values()){if(!Y.size)continue;entries+=X.size+Y.size;
  const pairs=X.size*Y.size;maxPairs=Math.max(maxPairs,pairs);
  const dense=policy==="dense"||(policy==="adaptive"&&pairs>n*(limit+1));
  if(dense)totalDense++;else totalSparse++;
  if(!dense){for(const [i,p] of X)for(const [j,q] of Y){const k=mod(i-j);if(p+q<ans[k])ans[k]=p+q;}}
  else{const v=cyclicCostJoin(n,limit,[...X],[...Y],true);for(let k=0;k<n;k++)ans[k]=Math.min(ans[k],v[k]);}
 }
 return {ans,totalDense,totalSparse,maxPairs,entries};
}

export {halfBall,halfSize,joinLine,cyclicCostJoin,adaptiveLine};
