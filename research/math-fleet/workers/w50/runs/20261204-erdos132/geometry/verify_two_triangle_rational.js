function twoTriangleRational(){
 const exp=270,F=1n<<BigInt(exp),fac=2145n;function pow(a,j,p){let x=1n;for(;j;j>>=1n,a=a*a%p)if(j&1n)x=x*a%p;return x;}
 let p,k,w;outer:for(k=fac;k<F;k+=2n*fac){p=k*F+1n;for(w=2n;w<=32n;w++)if(pow(w,(p-1n)/2n,p)===p-1n)break outer;}if(k>=F||p<=(1n<<256n))throw Error('bad Proth');
 const mod=x=>(x%p+p)%p,inv=x=>pow(mod(x),p-2n,p),pack=(a,b)=>mod(a)+p*mod(b);
 const add=(a,b)=>pack(a%p+b%p,a/p+b/p),sub=(a,b)=>pack(a%p-b%p,a/p-b/p),mul=(a,b)=>pack(a%p*(b%p)+w*(a/p)*(b/p),a%p*(b/p)+a/p*(b%p)),scale=(a,n)=>mul(a,mod(BigInt(n))),zero=0n,roots=new Map();
 function root(d){d=mod(d);if(!d)return 0n;if(roots.has(d))return roots.get(d);let v=d,ext=pow(v,(p-1n)/2n,p)!==1n;if(ext)v=mod(v*inv(w));
 let a=pow(v,(k+1n)/2n,p),t=pow(v,k,p),c=pow(w,k,p),m=exp;while(t!==1n){let i=1,z=t*t%p;while(z!==1n&&i<m){z=z*z%p;i++;}if(i>=m)throw Error('sqrt');const b=pow(c,1n<<BigInt(m-i-1),p);a=a*b%p;c=b*b%p;t=t*c%p;m=i;}
 const r=ext?pack(0n,a):a;if(mul(r,r)!==d)throw Error('incorrect root');roots.set(d,r);return r;}
 const A=[[5,-1],[-4,5],[-1,-4],[-1,5],[-4,-1],[5,-4]],old=[9n,36n,63n,81n],K=new Set(old),P=A.map(v=>v.map(t=>mod(BigInt(t)))),N=v=>add(add(mul(v[0],v[0]),mul(v[0],v[1])),mul(v[1],v[1])),dist=(a,b)=>N(a.map((x,i)=>sub(x,b[i]))),intN=v=>v[0]**2+v[0]*v[1]+v[1]**2,perp=v=>[-v[0]-2*v[1],2*v[0]+v[1]],dirs=new Map(),cand=new Map();
 function rec(v){if(N(v)===21n)return;const spec=P.map(a=>dist(v,a));if(!spec.some(x=>K.has(x))&&v.some(Boolean))throw Error('missing old spoke');if(new Set([...K,...spec]).size<=8)cand.set(v.join(','),{v,spec:[...new Set(spec.filter(s=>!K.has(s)))]});}
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){const V=A[j].map((x,k)=>x-A[i][k]),D=BigInt(intN(V)),B=perp(V),h=gcd(...B),e=B.map(x=>x/h);if(e[0]<0||!e[0]&&e[1]<0)e.forEach((x,k)=>e[k]=-x);dirs.set(e.join(','),e);
 for(const r of old)for(const s of old){if(4n*D*r<(D+r-s)**2n)continue;const lam=mod((D+r-s)*inv(2n*D)),w=root(mod((r-D*lam*lam)*inv(3n*D)));for(const z of [w,sub(0n,w)])rec(A[i].map((x,k)=>add(mod(BigInt(x)+lam*BigInt(V[k])),scale(z,B[k]))));}}
 for(const v of dirs.values()){const D=BigInt(intN(v)),q=inv(2n*D);for(const c of A){const d=BigInt(2*v[0]*c[0]+v[1]*c[0]+v[0]*c[1]+2*v[1]*c[1]);for(const r of old){const disc=d*d-4n*D*(21n-r);if(disc<0n)continue;const u=root(disc);for(const z of [u,sub(0n,u)]){const t=mul(add(mod(d),z),q);rec(v.map(x=>scale(t,x)));}}}}
 rec([0n,0n]);const C=[...cand.values()],M=C.map((c,i)=>C.slice(0,i).map(s=>dist(s.v,c.v))),Z=C.map((c,i)=>i);
 const integerSites=new Map();for(let x=-32;x<=32;x++)for(let y=-32;y<=32;y++)integerSites.set([mod(BigInt(x)),mod(BigInt(y))].join(','),[x,y]);
 const hist={},palettes=new Map();let nodes=0,maxAll=0,largeNonintegral=0,largeMin=20,keys=new Set(),big=0,nonint=new Set();
 function dfs(S,V,color){nodes++;maxAll=Math.max(maxAll,S.length);
 if(S.length>=5){const j=S.filter(i=>!integerSites.has(C[i].v.join(','))).length;hist[color.size+','+j]=(hist[color.size+','+j]||0)+1;largeMin=Math.min(largeMin,color.size);}
 if(S.length===5){const sk=[...color].map(String).sort().join(',');if(!palettes.has(sk))palettes.set(sk,{S,color});for(const i of S){keys.add(i);if(!integerSites.has(C[i].v.join(',')))nonint.add(i);}}
 if(S.length>=11){big++;if(S.some(i=>!integerSites.has(C[i].v.join(','))))largeNonintegral++;}
 for(let j=0;j<V.length;j++){const i=V[j],d=new Set([...color,...C[i].spec,...S.map(k=>M[i][k])]);if(d.size<=8)dfs([...S,i],V.slice(j+1),d);}}
 dfs([],Z,K);
 const fixed=[...keys].map(i=>integerSites.get(C[i].v.join(',')));if(fixed.some(v=>!v))throw Error('calibrated survivors outside integral grid');
 const O=fixed.map(v=>v.map(a=>mod(BigInt(a)))),U=new Map(),traces=[];
 function dot2(v,c){return 2*v[0]*c[0]+v[1]*c[0]+v[0]*c[1]+2*v[1]*c[1];}
 function push(v,t){const xy=v.map(c=>scale(t,c));if(!t||N(xy)===21n)return;const spec=[...new Set(P.map(z=>dist(xy,z)))];if(spec.length!==3||spec.some(v=>K.has(v)))return;U.set(xy.join(','),{v:xy,spec});}
 const mirror=[...dirs.values()].filter(v=>new Set(A.map(a=>dot2(v,a))).size===3);if(mirror.length!==3)throw Error('swap axes');
 for(const v of mirror){const D=BigInt(intN(v)),q=inv(2n*D);
 for(const y of fixed){const b=BigInt(dot2(v,y)),n=BigInt(intN(y));for(const k of old){const disc=b*b-4n*D*(n-k);if(disc<0n)continue;const u=root(disc);for(const z of [u,sub(0n,u)])push(v,mul(add(mod(b),z),q));}
 for(const x of A){const e=BigInt(dot2(v,x))-b;if(e)push(v,mod((21n-n)*inv(e)));}
 for(const x of fixed){const e=b-BigInt(dot2(v,x));if(e)push(v,mod((n-BigInt(intN(x)))*inv(e)));}}}
 const fixedSpec=O.map(y=>[...new Set(P.map(z=>dist(z,y)).filter(d=>!K.has(d)))]);
 const remote=[...U.values()],keep=[];
 for(const z of remote){const base=new Set([...K,...z.spec]),cols=O.map((y,i)=>new Set([...base,...fixedSpec[i],dist(z.v,y)])),V=O.map((_,i)=>i).filter(i=>cols[i].size<=8);let found=false;
 function five(S,start,col){if(S.length===5){found=true;return;}for(let j=start;!found&&j<V.length&&S.length+V.length-j>=5;j++){const i=V[j],d=new Set([...col,...cols[i],...S.map(k=>dist(O[i],O[k]))]);if(d.size<=8)five([...S,i],j+1,d);}}
 five([],0,base);if(found)keep.push(z);}
 const eligiblePoints=[...O,...keep.map(z=>z.v)],active=[...P,...eligiblePoints],edges=active.map((v,i)=>active.slice(0,i).map(u=>dist(u,v))),basePins=[0,1,2,3,4,5],histLarge={},freqRare={};let bound=6;
 function sweep(chosen,j,col){bound=Math.max(bound,chosen.length);if(chosen.length>=17){const T=new Map();for(const a of chosen)for(const b of chosen)if(b<a){const z=edges[a][b];T.set(z,(T.get(z)||0)+1);}const rare=[...T.values()].filter(z=>z<=chosen.length).length;freqRare[rare]=(freqRare[rare]||0)+1;histLarge[chosen.length]=(histLarge[chosen.length]||0)+1;}
 for(let i=j;i<active.length;i++){const c=new Set([...col,...chosen.map(k=>edges[i][k])]);if(c.size<=8)sweep([...chosen,i],i+1,c);}}
 sweep(basePins,6,K);traces.push({generatedU:U.size,eligibleU:keep.length,totalUpper:bound,histLarge,rareLowerHistogram:freqRare});
 return {p:p.toString(),completion:traces[0],coords:C.length,dirs:dirs.size,nodes,maxAll,largeNonintegral,big,largeMin,paletteCount:palettes.size,eligible:keys.size,nonint:nonint.size,hist};
}
const assert=require('node:assert/strict');const z=twoTriangleRational();assert.equal(z.coords,424);assert.equal(z.eligible,31);assert.equal(z.nonint,0);console.log(JSON.stringify(z));
