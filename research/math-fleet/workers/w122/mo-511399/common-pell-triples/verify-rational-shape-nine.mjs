function isqrt(n) {
  if (n < 0n) throw Error("negative radicand");
  if (n < 2n) return n;
  let y = 1n << BigInt((n.toString(2).length + 1) >> 1);
  for (;;) {
    const z = (y + n / y) >> 1n;
    if (z >= y) return y;
    y = z;
  }
}
function square(n) { const q = isqrt(n); return q*q === n; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a<0n ? -a : a; }

function lambdaSearch(Lmax,hDigits,cDigits,jmax){
 const capH=10n**BigInt(hDigits),capC=10n**BigInt(cDigits),stats={lambdas:0,heights:0,positions:0,integerPairs:0,regular:0,distinct:0,plus:0,minus:0,exactRoots:0},models=new Map,hits=[];
 for(let l=2;l<=Lmax;l++){stats.lambdas++;const L=BigInt(l),mu=L*L-1n;
 for(let k=1,old=0n,h=1n;h<=capH;k++,[old,h]=[h,2n*L*h-old]){stats.heights++;
   const B=mu*h,N=2n*h+1n,z=k===1?L:L*h-old;
   if(z*z!==1n+B*h)throw Error('height');
   function at(j,p,q) {
     const S=(p+q)/2n,C=S*S-mu;if(C>capC)return false;stats.positions++;
     if((h+1n)*p*p%mu||(h+1n)*q*q%mu)return true;stats.integerPairs++;
     const X=(h+1n)*p*p/mu-1n,Y=(h+1n)*q*q/mu-1n,v=(h+1n)*p*q;
     if(v%mu)return true;const w=v/mu-N;if(w<=0n||w%h||C<=B||X<=0n||Y<=0n)return true;stats.regular++;
     const R=w/h,marks=[X,Y,h,R];if(new Set(marks.map(String)).size!==4)return true;
     if(C!==1n+B+B*R)throw Error('regular identity');
     const key=B+','+C;let item=models.get(key);if(!item){if(!marks.every(x=>square((1n+x)*(1n+B*x)*(1n+C*x))))throw Error('positive mark');item={abc:['1',String(B),String(C)],src:[l,k,String(h),j],marks:new Set};models.set(key,item);}
     for(const x of marks)item.marks.add(String(x));
     for(const m of [L+1n,L-1n]){const sign=m===L+1n?1n:-1n,up=S-m-sign;if(up<=0n||up%(2n*m))continue;
       if(sign===1n)stats.plus++;else stats.minus++;const x=up/(2n*m);
       if(1n+C*x!==(1n+x)*(S-m)**2n)throw Error('moving identity');
       if(square(1n+B*x)){stats.exactRoots++;const already=item.marks.has(String(x));item.marks.add(String(x));hits.push([l,k,String(h),j,Number(sign),String(x),already]);}
     }return true;
   }
   let p=L-1n,q=(4n*h+1n)*(L-1n)-2n;
   for(let j=0;j<=jmax&&at(j,p,q);j++)[p,q]=[q,2n*N*q-p];
   p=L+1n;q=L-1n;for(let j=-1;j>=-jmax&&at(j,p,q);j--)[p,q]=[2n*N*p-q,p];
 }}
 const out=[...models.values()].map(r=>({...r,marks:[...r.marks]}));stats.distinct=out.length;
 return{Lmax,hDigits,cDigits,jmax,stats,hits,models:out};
}

function divisors(n) {
 const result=[1];let rest=n;
 for(let p=2;p*p<=rest;p+=p===2?1:2){if(rest%p)continue;const sz=result.length;let f=1;do{f*=p;rest/=p;for(let i=0;i<sz;i++)result.push(result[i]*f);}while(rest%p===0);}
 if(rest>1){const sz=result.length;for(let i=0;i<sz;i++)result.push(result[i]*rest);}
 return result;
}
function gcdNum(a,b){while(b)[a,b]=[b,a%b];return a;}
function rationalFixed(lo,hi) {
 const st={indices:0,shapes:0,divisibility:0,heightTests:0,heights:0,positiveModels:0,plus:0,minus:0},map=new Map,hits=[];
 for(let j=-hi;j<=hi;j++){const J=j+1;if(!J||Math.abs(j)<lo)continue;st.indices++;const ds=new Map;
   for(const v of divisors(4*Math.abs(J)))for(let u=v+1;u<18*Math.abs(J)*v;u++){
     if(gcdNum(u,v)!==1||u===v*J)continue;st.shapes++;
     const n=Math.abs((4*J/v)*(v*J-u)),delta=u*u-v*v,e=(u-v)%2?1:2,M=delta/(e*e);
     if(!ds.has(n))ds.set(n,divisors(n));
     for(const d0 of ds.get(n)){const h0=d0*v*v;if((h0+1)%M)continue;st.divisibility++;
       const h=BigInt(h0),B=BigInt(d0)*BigInt(delta);if(B<=1n)continue;st.heightTests++;if(!square(1n+B*h))continue;st.heights++;
       const U=BigInt(u),V=BigInt(v),D=BigInt(delta),N=2n*h+1n;let p=U-V,q=(4n*h+1n)*p-2n*V;
       for(let i=0;i<Math.abs(j);i++)[p,q]=j<0?[2n*N*p-q,p]:[q,2n*N*q-p];
       const X=(h+1n)*p*p/D-1n,Y=(h+1n)*q*q/D-1n,w=(h+1n)*p*q/D-N;
       if((h+1n)*p*p%D||(h+1n)*q*q%D||(h+1n)*p*q%D||w%h)throw Error('false congruence');
       const R=w/h,S=(p+q)/2n,C=(S*S-D)/(V*V),marks=[h,X,Y,R];
       if(X<=0n||Y<=0n||R<=0n||C<=B||new Set(marks.map(String)).size<4)continue;
       if((S*S-D)%(V*V)||C!==1n+B+B*R||!marks.every(x=>square((1n+x)*(1n+B*x)*(1n+C*x))))throw Error('four marked inputs');
       st.positiveModels++;const key=B+','+C;if(!map.has(key))map.set(key,{abc:['1',String(B),String(C)],src:[u,v,h0,j],marks:new Set});
       const r=map.get(key);for(const x of marks)r.marks.add(String(x));
       for(const sign of [-1n,1n]){const m=U+sign*V,up=S-m-sign*V;if(up<=0n||up%(2n*m))continue;
         const x=up/(2n*m);if(sign===1n)st.plus++;else st.minus++;
         if((1n+C*x)*V*V!==(1n+x)*(S-m)**2n)throw Error('moving identity');
         if(square(1n+B*x)){hits.push([u,v,h0,j,Number(sign),String(x),r.marks.has(String(x))]);r.marks.add(String(x));}
       }
     }
   }
 }
 return {stats:st,hits,models:[...map.values()].map(r=>({...r,marks:[...r.marks]}))};
}
function val(n,p){if(n<0n)n=-n;if(!n)throw Error('valuation of zero');let v=0;while(n%p===0n){n/=p;v++;}return v;}
function primeFactors(n){const f=[];for(let p=2n;p*p<=n;p+=p===2n?1n:2n){if(n%p)continue;const e=val(n,p);n/=p**BigInt(e);f.push([p,e]);}if(n>1n)f.push([n,1]);return f;}
function pairTimes(a,b,D){return [a[0]*b[0]+D*a[1]*b[1],a[0]*b[1]+a[1]*b[0]];}
function nineRational(u,v,C){
 const a=u-v,b=u+v,delta=a*b,T=isqrt(v*v*C+delta),D=T*T-delta;
 if(T*T!==v*v*C+delta||D<=0n||u<=v||C<=1n)throw Error('shape');
 const cuts=primeFactors(delta).map(([p,e])=>[p,e-2*val(2n*T,p),2*val(T*T-u*u,p)]).filter(r=>r[1]>0);
 if(!cuts.length)throw Error('missing local bound');
 const points=new Map;let words=0,integral=0,maxBound=0;
 for(let i=0;i<=2;i++)for(let k=0;k<=2;k++){
   const e=(i+k)%2;let num=a**BigInt(Math.max(0,2-i-k)),den=4n*delta**BigInt((4-i-k+e)/2)*a**BigInt(Math.max(0,i+k-2));
   const g=gcd(num,den);num/=g;den/=g;if(i%2)num=-num;
   let base=e?[T,1n]:[1n,0n];
   for(const [r,n] of [[-a,i],[-b,2-i],[a,k],[b,2-k]])for(let j=0;j<n;j++)base=pairTimes(base,[T+r,1n],D);
   base=base.map(z=>z*num);if(base[0]**2n-D*base[1]**2n!==den*den*(D-v*v)**2n)throw Error('unit norm');
   const bound=Math.min(...cuts.map(([p,s,n])=>Math.floor((n+val(den,p))/s)));maxBound=Math.max(maxBound,bound);
   for(const direction of[-1,1]){let H=base[0],V=base[1],d=den;
     for(let m=0;m<=bound;m++){
       if(m||direction===1){words++;const n=H-(D+v*v)*d,l=2n*D*d;if(n>0n&&n%l===0n){const x=n/l;
         if(V%(2n*v*d)||(V/(2n*v*d))**2n!==(1n+x)*(1n+C*x))throw Error('integer pair');
         integral++;if(!points.has(x))points.set(x,[i,k,direction*m]);}}
       if(m<bound){[H,V]=pairTimes([H,V],[2n*T*T-delta,BigInt(direction)*2n*T],D);d*=delta;}
     }
   }
 }
 return {words,integral,maxBound,points};
}
function allNine(rows){const stats={models:0,words:0,integral:0,unique:0,maxBound:0},hits=[],seen=new Set;
 for(const r of rows){const [u,v]=r.shape.map(BigInt),[A,B,C]=r.abc.map(BigInt),key=[u,v,B,C].join(',');if(seen.has(key))continue;seen.add(key);
   const z=nineRational(u,v,C);stats.models++;stats.words+=z.words;stats.integral+=z.integral;stats.unique+=z.points.size;stats.maxBound=Math.max(stats.maxBound,z.maxBound);
   for(const [x,tag]of z.points)if(square(1n+B*x)){if(!square((1n+x)*(1n+B*x)*(1n+C*x)))throw Error('cubic');hits.push({src:r.src,x:String(x),tag});}
 }return {stats,hits};
}
const original=lambdaSearch(200,100,1200,500);
const rational=rationalFixed(0,50);
const integerNine=allNine(original.models.map(r=>({...r,shape:[r.src[0],1]})));
const rationalNine=allNine(rational.models.map(r=>({...r,shape:r.src.slice(0,2)})));
const result={fixedIndex:rational.stats,fixedModels:rational.models.map(r=>r.src),integerNine,rationalNine};
console.log(JSON.stringify(result,null,2));
