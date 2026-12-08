function rationalTwoStep(){
 const ds=(a,b)=>(a[0]-b[0])**2n+(a[1]-b[1])**2n,scale=(k,p)=>[k*p[0],k*p[1]],sum=(a,b)=>[a[0]+b[0],a[1]+b[1]],dif=(a,b)=>[a[0]-b[0],a[1]-b[1]],J=p=>[-p[1],p[0]];
 const edges=P=>P.flatMap((_,i)=>P.slice(i+1).map((_,k)=>[i,i+k+1]));
 const rules=P=>[...edges(P).map(([i,j])=>[-1,i,j]),...P.flatMap((_,o)=>edges(P).map(([i,j])=>[o,i,j]))];
 function advance(P,rule,t){const [o,i,j]=rule,U=P[i],V=P[j],X=dif(V,U),den=o<0?2n:1n+t*t;
   const Q=o<0?sum(sum(U,V),scale(2n*t,J(X))):sum(scale(den,P[o]),sum(scale(1n-t*t,X),scale(2n*t,J(X))));
   return [...P.map(x=>scale(den,x)),Q];
 }
 const palette=P=>[...new Set(edges(P).map(([i,j])=>ds(P[i],P[j])))];
 const core=[[0n,0n],[1n,0n],[12n,31n]],out=[];
 for(const r of rules(core)){const A=advance(core,r,17n);if(palette(A).length!==5)throw Error("wrong four labels");let charts=0,roots=0,spokes=0;
   for(const w of rules(A)){const B=advance(A,w,41n),L=palette(B);if(L.length!==8||L.includes(0n))throw Error('wrong five labels');
     const [p,a,b]=B,ax=2n*(a[0]-p[0]),ay=2n*(a[1]-p[1]),bx=2n*(b[0]-p[0]),by=2n*(b[1]-p[1]),D=ax*by-ay*bx;
     if(!D)throw Error("degenerate anchor");const norm=v=>v[0]*v[0]+v[1]*v[1],LS=L.map(k=>k*D*D);
     for(const u of L)for(const v of L)for(const t of L){spokes++;const c=norm(a)-norm(p)+u-v,d=norm(b)-norm(p)+u-t;
       const xx=c*by-ay*d,yy=ax*d-c*bx,K=B.map(Z=>(xx-D*Z[0])**2n+(yy-D*Z[1])**2n);if(K[0]===u*D*D&&K.every(z=>LS.includes(z)))roots++;
     }charts++;
   }out.push({rule:r,charts,spokes,roots});
 }return out;
}
const result=rationalTwoStep();
if(result.length!==12||result.some(r=>r.charts!==30||r.roots!==0||r.spokes!==15360))throw Error("rational specialization failed");
console.log(JSON.stringify(result));
