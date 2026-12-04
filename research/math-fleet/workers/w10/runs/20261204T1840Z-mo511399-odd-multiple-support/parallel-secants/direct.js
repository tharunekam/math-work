function parallelSearch(minSum,maxSum,validate=false){
 const divisors=new Map, stats={minSum,maxSum,triads:0,disjointPairs:0,integerSquare:0,positiveIntegralC:0,integerIntercepts:0,admissibleAB:0,splitWithRepeat:0,distinctModels:0},hits=[];
 function ds(v){let d=divisors.get(v);if(d)return d;d=[];for(let j=1;j*j<=v;j++)if(v%j===0){d.push(j);if(j*j!==v)d.push(v/j);}divisors.set(v,d);return d;}
 function examine(R,T,controls=false){let [i,j,k,V,W]=R, [l,u,f,V2,W2]=T,S=i+j+k;
  if(i===l||i===u||i===f||j===l||j===u||j===f||k===l||k===u||k===f)return;
  stats.disjointPairs++;if(V2<V){[V,V2]=[V2,V];[W,W2]=[W2,W];}const v=V2-V;if(!v)return;
  const product=4*W*W2, sum=W+W2, w=W-W2;
  if(!Number.isSafeInteger(product+v*v))throw Error('unsafe square product');
  for(const h of ds(v)){const d=h*h,ns=product+d,z=Math.round(Math.sqrt(ns));if(z*z!==ns)continue;stats.integerSquare++;const m=v/h;
   for(const sign of [1,-1]){const nn=4*(sum+sign*z);if(nn<=0||nn%d)continue;const C=nn/d;if(C>m*m/S)continue;stats.positiveIntegralC++;
    const nraw=4*w+C*d;if(nraw%(4*h))continue;const n=nraw/(4*h),B=m*m-C*S;if(B<=0)continue;const A=2*m*n+C*V;
    if(!Number.isSafeInteger(A)||!Number.isSafeInteger(B))throw Error('unsafe coeff');
    stats.integerIntercepts++;if(A<3||A>C+2||B>C+A||B<3)continue; stats.admissibleAB++;
    for(let a=1;a*a*a<=C;a++){if(C%a)continue;const H=A-a,nc=C/a,dd=H*H-4*nc;if(dd<0)continue;const sd=Math.round(Math.sqrt(dd));
     if(sd*sd!==dd||(H-sd)%2)continue;const b=(H-sd)/2,c=(H+sd)/2;
     if(b<a||c<b||a*(b+c)+b*c!==B)continue;
     if(a===b||b===c){stats.splitWithRepeat++;if(controls)return [a,b,c,m,n,C];continue;}
     let gcd=(x,y)=>{while(y){[x,y]=[y,x%y];}return x;};if(gcd(gcd(a,b),c)!==1)continue;
     const marks=[i,j,k,l,u,f], roots=[];for(const X of marks){const p=[a,b,c].reduce((p,a)=>p*(1n+BigInt(a)*BigInt(X)),1n);let yy=1n<<BigInt((p.toString(2).length+1)>>1);while(true){let g=(yy+p/yy)>>1n;if(g>=yy)break;yy=g;}if(yy*yy!==p)throw Error('false positive');roots.push(String(yy));}
     stats.distinctModels++;hits.push({a,b,c,marks,roots,m,n}); 
    }
   }
  }
 }
 if(validate){let build=(p,q)=>{const s=[p*(p+q),q*(p+q),-p*q].map(t=>t*t-1).sort((a,b)=>a-b);return [...s,s[0]*s[1]+s[1]*s[2]+s[2]*s[0],s[0]*s[1]*s[2]];};return [build(1,9),build(5,6)];}
 for(let S=minSum;S<=maxSum;S++){const ts=[];for(let i=1;3*i<S;i++)for(let j=i+1;2*j<S-i;j++){const k=S-i-j;ts.push([i,j,k,i*j+i*k+j*k,i*j*k]);}stats.triads+=ts.length;
 for(let i=0;i<ts.length;i++)for(let j=i+1;j<ts.length;j++)examine(ts[i],ts[j]);}
 return {stats,hits};
}

function boundSearch(lo,hi,recordControls=false){
 const cache=new Map,hits=[],ctrl=[],stats={lo,hi,triads:0,pairs:0,window:0,divs:0,square:0,model:0};
 function divisors(v){let ds=cache.get(v);if(ds)return ds;ds=[];for(let h=1;h*h<=v;h++)if(v%h===0){ds.push(h);if(h*h!==v)ds.push(v/h);}cache.set(v,ds);return ds;}
 let limit=(hi/3)**6*4+(hi*hi/3)**2;if(limit>=2**51)throw Error("bounded integer arithmetic");
 for(let s=lo;s<=hi;s++){
  const P=[];for(let a=1;3*a<s;a++)for(let b=a+1;2*b<s-a;b++){const c=s-a-b;P.push({a,b,c,V:a*b+a*c+b*c,W:a*b*c});}P.sort((p,q)=>p.V-q.V);stats.triads+=P.length;
  for(let i=0;i<P.length;i++){const p=P[i];for(let j=i+1;j<P.length;j++){
    const q=P[j];if(p.a===q.a||p.a===q.b||p.a===q.c||p.b===q.a||p.b===q.b||p.b===q.c||p.c===q.a||p.c===q.b||p.c===q.c)continue;
    stats.pairs++;const v=q.V-p.V,w=q.W-p.W;if(v<=0||w<=0)continue;
    const H=p.V+q.V,K=p.W+q.W,Y=v*w,emin=Math.floor(Y/H)+1, emax=Math.min(Math.floor(Y/(H-2)),Math.floor((v*v-1)/(4*s)));
    if(emin>emax)continue;const W=w*w,S0=Math.max(1,W-2*K*emax+emax*emax),S1=Math.min(v*v,W-2*K*emin+emin*emin);
    if(S0>S1)continue;stats.window++;
    for(const h of divisors(v)){const d=h*h;if(d<S0||d>S1)continue;stats.divs++;const Z=4*p.W*q.W+d,z=Math.round(Math.sqrt(Z));if(z*z!==Z)continue;stats.square++;
      const e=K-z;if(e<emin||e>emax||4*e%d)continue;const C=4*e/d,m=v/h,nraw=-4*w+C*d;if(nraw%(4*h))continue;const n=nraw/(4*h),A=2*m*n+C*p.V,B=m*m-C*s;
      if(A<6||B<11||A>C||B>=C+A)continue;stats.model++;
      for(let a=1;a*a*a<=C;a++){if(C%a)continue;const H=A-a,bc=C/a,dd=H*H-4*bc;if(!Number.isSafeInteger(dd))throw Error("coefficient discriminant");if(dd<0)continue;
       const D=Math.round(Math.sqrt(dd));if(D*D!==dd||(H-D)%2)continue;const b=(H-D)/2,c=(H+D)/2;if(b<=a||c<=b||a*(b+c)+b*c!==B)continue;
       const mark=[p.a,p.b,p.c,q.a,q.b,q.c],roots=[];for(const x of mark){const X=BigInt(x),u=(1n+BigInt(a)*X)*(1n+BigInt(b)*X)*(1n+BigInt(c)*X);let y=1n<<BigInt((u.toString(2).length+1)>>1);while(true){let t=(y+u/y)>>1n;if(t>=y)break;y=t;}if(y*y!==u)throw Error("false square");roots.push(String(y));}
       hits.push({a,b,c,mark,roots,m,n,n2:n-C*h/2});
      }
    }
  }}
 }
 return {stats,hits};
}
if (require.main===module) {
 console.log(JSON.stringify({baseline:parallelSearch(6,100),direct:[boundSearch(6,100),boundSearch(101,200)]},null,2));
}
